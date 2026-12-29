import WTGuard
open Finset
namespace GraphRegularity.WT
open Machine Cost TableRun
variable {V : Type} [Fintype V] [DecidableEq V] {n a d : ℕ}
variable (e : Fin n ≃ V) (B : V × V → ℚ) (xs : List V)

def put : List V → Row n
  | [] => blank n
  | v::vs => unite (singleton n (e.symm v)) (put vs)

omit [Fintype V] in
theorem put_eq : put e xs = encode e xs.toFinset := by
  induction xs with
  | nil => simp [put,blank_eq e]
  | cons v vs ih =>
    rw [put,singleton_eq,ih,unite_eq,singleton_union,List.toFinset_cons]

def padded (z : List V) (l : List (Row n)) :=
  l.flatMap fun x => (List.range (n+1)).map fun k => unite x (put e (z.take k))

def perPad (n : ℕ) := (20*n+32)*(n+2)
def preparePad : Timed (List (Row n)) :=
  let l := allRows e (xs.filter (meets e B))
  let z := xs.filter fun i => !(meets e B i)
  let L := padded e z l.1
  (L,l.2+2*guardPrice n+L.length*perPad n)

variable {B} {A : Mat V} (ha : ∀ p, (B p:ℝ) = A p) (bin : Loops.Binary A)
variable (E : Fin (Fintype.card V) ≃ V)
include ha bin
theorem prepPad_eq :
    (preparePad E B xs).1 = (padList B xs).map (encode E) := by
  unfold preparePad
  dsimp only
  rw [meets_eq E ha bin,all_eq]
  unfold padded padList
  simp only [List.flatMap_map,List.map_flatMap,List.map_map,Function.comp_def,put_eq,unite_eq]

theorem prepPad_time :
    let n := Fintype.card V
    let k := (padList B xs).length
    (preparePad E B xs).2 ≤ (20*n+32)*(2*k)+2*guardPrice n+k*perPad n := by
  have eq := congrArg List.length (prepPad_eq xs ha bin E)
  rw [List.length_map] at eq
  have l : 2^(xs.filter (meets E B)).length ≤ (padList B xs).length := by
    rw [meets_eq E ha bin]
    simp only [padList,List.length_flatMap,List.length_map,List.length_range,
      List.map_const',List.sum_replicate,smul_eq_mul,all_length]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  let x := xs.filter (meets E B)
  exact Nat.add_le_add (Nat.add_le_add_right
    ((all_time E x).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ l))) _)
    (Nat.mul_le_mul_right _ eq.le)

def padWords (B : V × V → ℚ) (a : ℕ) (ok : ℕ → Bool) (b : Bool) :=
  let L := preparePad e B xs
  let t := walk e B b a ok L.1
  (t.1,L.2+t.2)

def padBound (n a d : ℕ) :=
  let k := d*(n+1)^2
  (20*n+32)*(2*k)+2*guardPrice n+k*perPad n+(n+1+k*scanCharge n a)

theorem pad_ok (hn : xs.Nodup) (hu : xs.toFinset = univ)
    (hb : ∀ p, Bits a (B p:ℝ)) (ok : ℕ → Bool) (b : Bool)
    (cap : (Loops.pool A).card ≤ d*(Fintype.card V+1)) :
    let t := padWords E xs B a ok b
    t.1 = encode E (padQuery B xs ok b).1 ∧ t.2 ≤ padBound (Fintype.card V) a d := by
  have l := (DPTime.generated_le A).trans (Nat.mul_le_mul_right _ cap)
  rw [mul_assoc,← sq,← padLength xs hn hu ha] at l
  obtain ⟨eq,tm⟩ := walk_ok E B b hb ok (padList B xs)
  have p := prepPad_time xs ha bin E
  unfold padWords
  dsimp only
  rw [prepPad_eq xs ha bin E]
  refine ⟨eq,(Nat.add_le_add p tm).trans ?_⟩
  unfold padBound
  dsimp only
  gcongr

end GraphRegularity.WT
