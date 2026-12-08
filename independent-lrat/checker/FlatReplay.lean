import FastPlacement

namespace TournamentLRAT.FlatReplay

private def requireEnv (name : String) : IO String := do
  let some value ← IO.getEnv name
    | throw (IO.userError s!"missing environment variable {name}")
  return value

private def patternWords (raw : String) : IO (List Nat) := do
  if raw.isEmpty then return []
  (raw.splitOn ",").mapM fun code => do
    let some n := code.toNat?
      | throw (IO.userError s!"invalid pattern word {code}")
    if n ≥ 2 ^ 21 then
      throw (IO.userError s!"pattern word {n} exceeds 21 bits")
    return n

private def measure (label : String) (check : Unit → Except String Bool) : IO Unit := do
  let start ← IO.monoMsNow
  let verdict := check ()
  let elapsed := (← IO.monoMsNow) - start
  match verdict with
  | .ok true => IO.println s!"s VERIFIED FLAT UNSAT ({label}, {elapsed} ms)"
  | .ok false => throw (IO.userError s!"LRAT rejected by {label}")
  | .error message => throw (IO.userError s!"{label}: {message}")

private def replay : IO Unit := do
  let cube ← requireEnv "TOURNAMENT_FLAT_CUBE"
  let words ← patternWords (← requireEnv "TOURNAMENT_FLAT_WORDS")
  let dimacs ← IO.FS.readBinFile (← requireEnv "TOURNAMENT_FLAT_CNF")
  let proof ← IO.FS.readBinFile (← requireEnv "TOURNAMENT_FLAT_LRAT")
  measure "cached support masks" fun _ => FastPlacement.checkFlatFast cube words dimacs proof
  if (← IO.getEnv "TOURNAMENT_FLAT_REFERENCE") == some "1" then
    measure "reference enumerator" fun _ => FlatReceipt.checkFlat cube words dimacs proof

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
#eval replay

end TournamentLRAT.FlatReplay
