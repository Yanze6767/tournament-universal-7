import R1GuardCover
import Lean.Data.Json

namespace TournamentLRAT.R1GuardReplay

open Lean R1GuardCover

private def readMasks (text : String) : Except String (List (Nat × Nat)) := do
  let summary ← Json.parse text
  let rows ← summary.getObjValAs? (Array Json) "rows"
  rows.toList.zipIdx.mapM fun (row, expected) => do
    let index ← row.getObjValAs? Nat "index"
    if index != expected then
      throw s!"expected guard index {expected}, read {index}"
    let [positive, negative] ← row.getObjValAs? (List Nat) "fixed"
      | throw s!"expected two fixed masks at guard index {index}"
    return (positive, negative)

private def replay : IO Unit := do
  let some path ← IO.getEnv "TOURNAMENT_R1_SUMMARY"
    | throw (IO.userError "missing environment variable TOURNAMENT_R1_SUMMARY")
  let text ← IO.FS.readFile path
  let start ← IO.monoMsNow
  match readMasks text with
  | .error message => throw (IO.userError message)
  | .ok masks =>
    unless check masks do
      throw (IO.userError "overlap-one guard inventory or coverage rejected")
    let elapsed := (← IO.monoMsNow) - start
    IO.println s!"s VERIFIED GUARD COVER p1-01 ({masks.length} listed leaves, 234 placements, 6 checked moves, {elapsed} ms)"

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
#eval replay

end TournamentLRAT.R1GuardReplay
