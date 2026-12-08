"""Check the Lean LRAT executable on positive and negative test inputs."""

import argparse
from pathlib import Path
import subprocess
import tempfile
from time import perf_counter


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checker", type=Path)
    parser.add_argument("cadical", type=Path)
    args = parser.parse_args()
    checker = args.checker.resolve(strict=True)
    cadical = args.cadical.resolve(strict=True)

    with tempfile.TemporaryDirectory() as directory:
        test = Path(directory)
        cnf = test / "contradiction.cnf"
        data = b"c XOR contradiction\r\np cnf 2 4\r\n1 2 0\r\n1 -2 0\r\n-1 2 0\r\n-1 -2 0\r\n"
        cnf.write_bytes(data)
        sat = test / "satisfiable.cnf"
        sat.write_bytes(data.replace(b"-1 -2 0", b"-1 2 0"))
        malformed = test / "malformed.cnf"
        malformed.write_bytes(data.replace(b"1 2 0", b"1-2 0"))
        sparse = test / "sparse.lrat"
        sparse.write_bytes(b"9 1 0 1 2 0\n15 0 9 3 4 0\n")
        bad = test / "bad.lrat"
        bad.write_bytes(b"5 0 1 0\n")

        for binary in (0, 1):
            proof = test / f"solver-{binary}.lrat"
            result = subprocess.run(
                [cadical, "--lrat", f"--binary={binary}", cnf, proof],
                capture_output=True, text=True, timeout=10,
            )
            if result.returncode != 20:
                raise RuntimeError(f"CaDiCaL did not report UNSAT: {result}")
            check(checker, f"CaDiCaL binary={binary}", cnf, proof, 0)
            check(checker, f"SAT substitution binary={binary}", sat, proof, 1)

        check(checker, "sparse proof IDs", cnf, sparse, 0)
        check(checker, "invalid hint", cnf, bad, 1)
        check(checker, "malformed DIMACS", malformed, sparse, 2)


def check(checker: Path, label: str, cnf: Path, proof: Path, expected: int) -> None:
    start = perf_counter()
    result = subprocess.run(
        [checker, cnf, proof], capture_output=True, text=True, timeout=10,
    )
    if result.returncode != expected or ("s VERIFIED UNSAT" in result.stdout) != (expected == 0):
        raise RuntimeError(f"{label}: expected exit code {expected}, got {result}")
    print(f"{label}: exit {result.returncode}, {perf_counter()-start:.3f} s")


if __name__ == "__main__":
    main()
