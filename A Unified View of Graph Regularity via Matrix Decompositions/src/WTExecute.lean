import WTTree
import WTGeneric
open Finset
namespace GraphRegularity.WT
open Machine Cost Algorithmic TableRun
variable {V : Type} [Fintype V] [DecidableEq V] {n a c q : ℕ}

def grid (h : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => grid h k+h+h

theorem grid_eq (h k : ℕ) : grid h k = 1+2*k*h := by
  induction k with
  | zero => simp [grid]
  | succ k ih => rw [grid,ih]; ring

def Ready (n a c q : ℕ) : Option (Data V) → Prop
  | none => n ≤ c*q^2
  | some Z => (∀ i, Bits a (Z.w i:ℝ)) ∧ 0 < Z.len ∧ Z.len ≤ n ∧ Z.len ≤ c*q^2

def executeWords (e : Fin n ≃ V) (v : V) (xs : List V) (B : V × V → ℚ) (ok : ℕ → Bool)
    (b : Bool) (a : ℕ) : Option (Data V) → Timed (Row n)
  | none => exhaustive e B ok b xs a
  | some Z =>
    let t := prepare v xs
    let u := run e B ok b Z.w Z.masks a (grid t.1.2 Z.len) t.1.1
    (u.1,t.2+4*Z.len+4+u.2)

def total (n a c q : ℕ) := prep n + 4*n+4 + limit n a c q

theorem executed (E : Fin (Fintype.card V) ≃ V) (v : V) (xs : List V)
    (hn : xs.Nodup) (hu : xs.toFinset = univ)
    (B : V × V → ℚ) (hb : ∀ p, Bits a (B p:ℝ))
    (ok : ℕ → Bool) (b : Bool) {Z : Option (Data V)} (h : Ready (Fintype.card V) a c q Z) :
    let u := executeWords E v xs B ok b a Z
    u.1 = encode E (execute v xs B ok b Z).1 ∧
    u.2 ≤ total (Fintype.card V) a c q := by
  have sz := List.toFinset_card_of_nodup hn
  rw [hu,card_univ] at sz
  cases Z with
  | none =>
    obtain ⟨eq,tm⟩ := exhaustive_ok E B ok b v xs sz.symm hb (c := c) (q := q) h
    exact ⟨eq,tm.trans (Nat.le_add_left _ _)⟩
  | some Z =>
    obtain ⟨hw,hr,hl,hc⟩ := h
    obtain ⟨ht,eq,hh⟩ := make_ok v xs hn hu
    obtain ⟨ans,cost⟩ := solved B ok b Z.w Z.masks E hb hw hr hl hc _ ht eq hh
    obtain ⟨p,t⟩ := prep_ok v xs
    rw [← sz] at t
    rw [executeWords,execute]
    dsimp only
    rw [p]
    dsimp only
    rw [depth_eq,grid_eq]
    exact ⟨ans,Nat.add_le_add (Nat.add_le_add_right
      (Nat.add_le_add t (Nat.mul_le_mul_left _ hl)) _) cost⟩

omit [DecidableEq V] in
theorem ready_of_fits [Nonempty V] {D : Option (Output V)} {Z : Option (Data V)}
    (fit : TableRun.Fits D Z) (cap : Fast.Cap D c q)
    (hw : ∀ v, D = some v → v.len ≤ Fintype.card V ∧ ∀ i, Bits a (v.e i)) :
    Ready (Fintype.card V) a c q Z := by
  cases D with
  | none =>
    cases Z with
    | some z => contradiction
    | none => exact cap.1.le
  | some v =>
    cases Z with
    | none => contradiction
    | some z =>
      obtain ⟨w,eq,rfl⟩ := fit
      exact ⟨fun i => (eq i).symm ▸ (hw v rfl).2 i,cap.1,(hw v rfl).1,cap.2.1⟩

end GraphRegularity.WT
