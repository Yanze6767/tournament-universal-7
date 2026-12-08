import Std.Tactic.BVDecide.LRAT.Checker
import Std.Tactic.BVDecide.LRAT.Parser
import Std.Data.HashMap

open Std.Sat
open Std.Tactic.BVDecide

namespace TournamentLRAT

open Std.Internal.Parsec Std.Internal.Parsec.ByteArray

private def isSpace (byte : UInt8) : Bool :=
  byte == 9 || byte == 10 || byte == 13 || byte == 32

private def whitespaceOrEof : Parser Unit := do
  if !(← isEof) && !isSpace (← peek!) then
    fail "expected whitespace between DIMACS tokens"

private partial def skipComments : Parser Unit := do
  ws
  unless ← isEof do
    if (← peek!) == 'c'.toUInt8 then
      let _ ← many (satisfy fun byte => byte != 10 && byte != 13)
      skipComments

private def readNatural : Parser Nat := do
  let value ← digits
  whitespaceOrEof
  return value

private partial def readClause (variables : Nat) (clause : CNF.Clause Nat) :
    Parser (CNF.Clause Nat) := do
  skipComments
  let negative := (← peek!) == '-'.toUInt8
  if negative then skipByteChar '-'
  let atom ← readNatural
  if atom == 0 then
    if negative then fail "negative zero in DIMACS clause"
    return clause
  else if atom > variables then
    fail s!"variable {atom} exceeds the DIMACS header bound {variables}"
  else
    readClause variables (clause.add (atom - 1) (!negative))

/-- Parse the stated number of clauses, preserving their numbering and literal order. -/
def parseDimacs (bytes : ByteArray) : Except String (CNF Nat) := Parser.run (do
  skipComments
  skipByteChar 'p'
  whitespaceOrEof
  ws
  skipString "cnf"
  whitespaceOrEof
  ws
  let variables ← readNatural
  ws
  let count ← readNatural
  let mut clauses := #[]
  for _ in [:count] do
    clauses := clauses.push (← readClause variables .empty)
  skipComments
  eof
  return ⟨clauses⟩) bytes

private def actionId : LRAT.IntAction → Option Nat
  | .addEmpty id _ | .addRup id _ _ | .addRat id _ _ _ _ => some id
  | .del _ => none

private def isDense (initial : Nat) (proof : Array LRAT.IntAction) : Bool := Id.run do
  let mut next := initial + 1
  for step in proof do
    if let some id := actionId step then
      if id != next then return false
      next := next + 1
  return true

/-- Preserve all clauses and deletions while translating sparse LRAT IDs to the
implicit sequential numbering of Lean 4.36's checker. Input clauses retain their IDs.
The translated proof is fully checked even if this preprocessing is wrong. -/
def compactProof (initial : Nat) (proof : Array LRAT.IntAction) :
    Except String (Array LRAT.IntAction) := do
  if isDense initial proof then return proof
  let mut ids : Std.HashMap Nat Nat := {}
  let mut next := initial + 1
  let mut result := Array.mkEmpty proof.size
  for step in proof do
    let mapId (original : Nat) : Except String Nat :=
      if original != 0 && original ≤ initial then .ok original
      else match ids[original]? with
        | some id => .ok id
        | none => .error s!"LRAT refers to unknown clause ID {original}"
    let translated ← match step with
      | .del deleted => pure (.del (← deleted.mapM mapId))
      | .addEmpty _ hints => pure (.addEmpty next (← hints.mapM mapId))
      | .addRup _ clause hints => pure (.addRup next clause (← hints.mapM mapId))
      | .addRat _ clause pivot rup rat => do
        let rup ← rup.mapM mapId
        let rat ← rat.mapM fun (id, hints) => do
          return (← mapId id, ← hints.mapM mapId)
        pure (.addRat next clause pivot rup rat)
    if let some id := actionId step then
      if id ≤ initial || ids.contains id then
        throw s!"LRAT reuses clause ID {id}"
      ids := ids.insert id next
      next := next + 1
    result := result.push translated
  return result

/-- Run the verified checker on the parsed DIMACS formula and text/binary LRAT. -/
def checkBytes (dimacs lrat : ByteArray) : Except String Bool :=
  match parseDimacs dimacs with
  | .error e => .error e
  | .ok cnf =>
    match LRAT.parseLRATProof lrat with
    | .error e => .error e
    | .ok proof =>
      match compactProof cnf.clauses.size proof with
      | .error e => .error e
      | .ok actions => .ok (LRAT.check actions cnf)

theorem checkBytes_sound {dimacs lrat : ByteArray} (success : checkBytes dimacs lrat = .ok true) :
    ∃ cnf, parseDimacs dimacs = .ok cnf ∧ cnf.Unsat := by
  cases hc : parseDimacs dimacs with
  | error e => simp [checkBytes, hc] at success
  | ok cnf =>
    cases hp : LRAT.parseLRATProof lrat with
    | error e => simp [checkBytes, hc, hp] at success
    | ok proof =>
      cases ht : compactProof cnf.clauses.size proof with
      | error e => simp [checkBytes, hc, hp, ht] at success
      | ok translated =>
        have accepted : LRAT.check translated cnf = true := by
          simpa [checkBytes, hc, hp, ht] using success
        exact ⟨cnf, rfl, LRAT.check_sound translated cnf accepted⟩

#print axioms checkBytes_sound

end TournamentLRAT

def main (args : List String) : IO UInt32 := do
  match args with
  | [formulaPath, proofPath] =>
    try
      let formula ← IO.FS.readBinFile formulaPath
      let proof ← IO.FS.readBinFile proofPath
      match TournamentLRAT.checkBytes formula proof with
      | .ok true =>
        IO.println "s VERIFIED UNSAT"
        return 0
      | .ok false =>
        IO.eprintln "s REJECTED LRAT"
        return 1
      | .error message =>
        IO.eprintln s!"s INVALID INPUT: {message}"
        return 2
    catch e =>
      IO.eprintln s!"s INPUT ERROR: {e}"
      return 2
  | _ =>
    IO.eprintln "usage: check-lrat FORMULA.cnf CERTIFICATE.lrat"
    return 2
