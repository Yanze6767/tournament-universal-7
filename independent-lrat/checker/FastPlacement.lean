import FlatReceipt

/-!
A support-mask implementation of the sparse placement enumerator.
The reference path remains in PlacementAudit and FlatReceipt. The
optimized search has an equality proof to the reference enumeration
and preserves the order of all rows as well as their membership.
-/

namespace TournamentLRAT.FastPlacement

open OverlapAudit PlacementAudit

def hostVertices : List HostVertex := List.finRange 13

def bitMask (p : HostVertex → Bool) : List HostVertex → Nat
  | [] => 0
  | v :: rest => (if p v then 2 ^ v.val else 0) ||| bitMask p rest

theorem bitMask_test {p : HostVertex → Bool} {xs : List HostVertex}
    (v : HostVertex) :
    (bitMask p xs).testBit v.val = (xs.contains v && p v) := by
  induction xs with
  | nil => simp [bitMask]
  | cons w rest ih =>
    by_cases h : v = w
    · subst w
      cases bit : p v <;> simp [bitMask, bit, ih]
    · have different : w.val ≠ v.val := fun e => h (Fin.ext e.symm)
      cases bit : p w <;> simp [bitMask, bit, Nat.testBit_two_pow_of_ne different, ih, h]

def permits (cube : Fixed) (b : HostVertex) (dir : Bool) (a : HostVertex) : Bool :=
  !(a == b) && isCompatible cube (signedArc a b dir)

abbrev Support := Vector (Nat × Nat) 13
abbrev Directions := Vector (Vector Bool 7) 7

def makeSupport (cube : Fixed) : Support :=
  Vector.ofFn fun b => (bitMask (permits cube b false) hostVertices,
                         bitMask (permits cube b true) hostVertices)

def getSupport (support : Support) (b : HostVertex) (dir : Bool) : Nat :=
  let pair := support[b.val]'b.isLt
  if dir then pair.2 else pair.1

theorem getSupport_correct (cube : Fixed) (a b : HostVertex) (dir : Bool) :
    (getSupport (makeSupport cube) b dir).testBit a.val = permits cube b dir a := by
  cases dir <;> simp [getSupport, makeSupport, bitMask_test, hostVertices, List.mem_finRange]

def makeDirections (P : Pattern) : Directions := Vector.ofFn fun a => Vector.ofFn (P a)

def direction (dirs : Directions) (a b : Vertex) : Bool :=
  let row := dirs[a.val]'a.isLt
  row[b.val]'b.isLt

theorem direction_correct (P : Pattern) (a b : Vertex) :
    direction (makeDirections P) a b = P a b := by
  simp [direction, makeDirections]

def candidates (support : Support) (dirs : Directions) (role : Vertex) : List RoleAssignment → Nat
  | [] => 2 ^ 13 - 1
  | (b,j) :: tail =>
    getSupport support j (direction dirs role b) &&& candidates support dirs role tail

theorem candidates_bit (cube : Fixed) (P : Pattern) (role : Vertex)
    (row : List RoleAssignment) (v : HostVertex) :
    (candidates (makeSupport cube) (makeDirections P) role row).testBit v.val =
      row.all (entryFits P cube (role,v)) := by
  induction row with
  | nil =>
    change (2 ^ 13 - 1 : Nat).testBit v.val = true
    rw [Nat.testBit_two_pow_sub_one]
    exact decide_eq_true v.isLt
  | cons next rest ih =>
    obtain ⟨b,j⟩ := next
    simp [candidates, getSupport_correct, direction_correct, permits, entryFits, entryLiteral, ih]

def enumerateMasked (support : Support) (dirs : Directions) :
    List Vertex → List (List RoleAssignment)
  | [] => [[]]
  | role :: roles =>
    let tails := enumerateMasked support dirs roles
    tails.flatMap fun tail =>
      let mask := candidates support dirs role tail
      (hostVertices.filter fun v => mask.testBit v.val).map fun v => (role,v) :: tail

theorem enumerateMasked_eq (cube : Fixed) (P : Pattern) (roles : List Vertex) :
    enumerateMasked (makeSupport cube) (makeDirections P) roles =
      PlacementAudit.enumerate P cube roles := by
  induction roles with
  | nil => rfl
  | cons role rest ih =>
    simp [enumerateMasked, PlacementAudit.enumerate, ih, candidates_bit, hostVertices]

def fastPlacements (support : Support) (cube : Fixed) (P : Pattern) : List Placement :=
  (enumerateMasked support (makeDirections P) vertices).map (freeDemands P cube)

theorem fastPlacements_eq (cube : Fixed) (P : Pattern) :
    fastPlacements (makeSupport cube) cube P = placements P cube := by
  simp [fastPlacements, enumerateMasked_eq, placements]

def neededFast (cube : Fixed) (words : List Nat) : List (Encoding.Pattern Arc) :=
  let support := makeSupport cube
  words.map fun w =>
    ((fastPlacements support cube (patternOfCode w)).map FlatReceipt.normalizeTerm).eraseDups

theorem neededFast_eq (cube : Fixed) (words : List Nat) :
    neededFast cube words = FlatReceipt.needed cube words := by
  simp [neededFast, FlatReceipt.needed, fastPlacements_eq]

def verifyFormulaFast (cube : Fixed) (words : List Nat) (cnf : Std.Sat.CNF Nat) : Bool :=
  let terms := FlatReceipt.gather cnf
  let requirements := neededFast cube words
  cnf.clauses.toList.all fun c =>
    c.literals.all (fun l => (FlatReceipt.liftAtom terms l.1).isSome) &&
    FlatReceipt.allowedClause cube requirements (c.relabel (FlatReceipt.atomFor terms)).literals

theorem verifyFormulaFast_eq (cube : Fixed) (words : List Nat) (cnf : Std.Sat.CNF Nat) :
    verifyFormulaFast cube words cnf = FlatReceipt.verifyFormula cube words cnf := by
  simp [verifyFormulaFast, FlatReceipt.verifyFormula, neededFast_eq]

def checkFlatFast (cubeWord : String) (words : List Nat) (dimacs lrat : ByteArray) : Except String Bool :=
  match parseCube cubeWord with
  | none => .error "invalid template word"
  | some cube =>
    match parseDimacs dimacs with
    | .error e => .error e
    | .ok cnf =>
      if verifyFormulaFast cube words cnf then checkBytes dimacs lrat
      else .error "unsupported or unproved clause in flat recipe"

theorem checkFlatFast_eq (cubeWord : String) (words : List Nat) (dimacs lrat : ByteArray) :
    checkFlatFast cubeWord words dimacs lrat = FlatReceipt.checkFlat cubeWord words dimacs lrat := by
  cases parsed : parseCube cubeWord with
  | none => simp [checkFlatFast, FlatReceipt.checkFlat, parsed]
  | some cube =>
    cases read : parseDimacs dimacs <;> simp [checkFlatFast, FlatReceipt.checkFlat, parsed, read,
      verifyFormulaFast_eq]

theorem checkFlatFast_sound {cubeWord : String} {words : List Nat} {dimacs lrat : ByteArray}
    (accepted : checkFlatFast cubeWord words dimacs lrat = .ok true) :
    ∃ cube, parseCube cubeWord = some cube ∧
      ∀ T, oriented T → respects T cube → ¬ universalAt7 T :=
  FlatReceipt.checkFlat_sound (checkFlatFast_eq cubeWord words dimacs lrat ▸ accepted)

#print axioms enumerateMasked_eq
#print axioms checkFlatFast_sound

end TournamentLRAT.FastPlacement
