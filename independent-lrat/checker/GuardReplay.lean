import GuardCover
import Lean.Data.Json

namespace TournamentLRAT.GuardReplay

open Lean GuardCover OverlapAudit

private def flag (row : Json) (name : String) : Except String Bool :=
  match row.getObjVal? name with
  | .error _ => .ok false
  | .ok value => fromJson? value

private def readReversal (text : String) : Except String GuardCover.Move := do
  let ids : List Nat ← fromJson? (← Json.parse text)
  if ids.length != 13 then
    throw "a relabeling needs thirteen labels"
  let labels ← ids.mapM fun i =>
    if bound : i < 13 then pure (⟨i, bound⟩ : HostVertex)
    else throw s!"host label {i} is out of range"
  let table := labels.toArray
  return ⟨fun i => table.getD i.val 0, true⟩

private def checkArchive (text caseName reversalLabels : String)
    (leafTest : Option (Nat × String)) : Except String (Nat × Bool) := do
  let archive ← (← Json.parse text).getArr?
  let rows ← archive.toList.filterM fun row => do
    return (← row.getObjValAs? String "case") == caseName
  let [row] := rows | throw s!"expected one partition for {caseName}"
  let cube ← row.getObjValAs? String "cube"
  let word ← row.getObjValAs? Nat "guard_code"
  let count ← row.getObjValAs? Nat "total_leaves"
  let guards ← row.getObjValAs? (List (List Int)) "leaf_literals"
  if guards.length != count || word ≥ 2 ^ 21 then
    throw "inconsistent guard count or invalid 21-bit pattern word"
  let rotation ← flag row "outside_rotation"
  let reversal ← flag row "guard_reversal"
  let coverage ← match rotation, reversal with
    | false, false => pure (checkSigned cube word guards)
    | true, false => pure (checkSignedOrbit cube word guards ([0,1,2].map outsideRotation))
    | false, true => do
      let reverse ← readReversal reversalLabels
      pure (checkSignedOrbit cube word guards [⟨id, false⟩, reverse])
    | true, true => throw "choose one archived orbit reduction"
  let leafOK ← match leafTest with
    | none => pure true
    | some (index, leafWord) =>
      match guards[index]? with
      | none => throw s!"leaf {index} is outside the archive"
      | some guard => pure (checkLeafWord cube guard leafWord)
  return (count, coverage && leafOK)

private def requireEnv (name : String) : IO String := do
  let some value ← IO.getEnv name
    | throw (IO.userError s!"missing environment variable {name}")
  return value

private def replay : IO Unit := do
  let path ← requireEnv "TOURNAMENT_GUARD_ARCHIVE"
  let caseName ← requireEnv "TOURNAMENT_GUARD_CASE"
  let reversalLabels := (← IO.getEnv "TOURNAMENT_GUARD_REVERSAL").getD "[]"
  let leafTest ← match ← IO.getEnv "TOURNAMENT_GUARD_LEAF_INDEX", ← IO.getEnv "TOURNAMENT_GUARD_LEAF_CUBE" with
    | none, none => pure none
    | some rawIndex, some word =>
      let some index := rawIndex.toNat? | throw (IO.userError "invalid guard index")
      pure (some (index, word))
    | _, _ => throw (IO.userError "set both optional leaf variables")
  let text ← IO.FS.readFile path
  let start ← IO.monoMsNow
  let verdict := checkArchive text caseName reversalLabels leafTest
  let elapsed := (← IO.monoMsNow) - start
  match verdict with
  | .ok (count, true) =>
    IO.println s!"s VERIFIED GUARD COVER {caseName} ({count} listed leaves, {elapsed} ms)"
  | .ok (_, false) => throw (IO.userError s!"guard cover or selected leaf failed for {caseName}")
  | .error message => throw (IO.userError message)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
#eval replay

end TournamentLRAT.GuardReplay
