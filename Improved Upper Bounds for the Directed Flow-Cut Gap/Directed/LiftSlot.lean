import Directed.LiftReal
namespace Directed.Potential
open Finset Poly Height
variable {V : Type} [Fintype V] [LinearOrder V] (G : V → V → Prop) [DecidableRel G]
    (U : Finset V) (a b : V) (B : ℚ) {n k : ℕ} (ix : V ≃ Fin n)

def entry (w : Word (n+1)) (j : V) :=
  Emit.lookup G U a b ix (fun i => if j=i then 1 else 0) (fun S => if j ∈ S then -1 else 0) w
def charge (w : Word (n+1)) := Emit.lookup G U a b ix (fun _ => 4*B) (fun _ => -1) w

theorem pick_row (w : Word (n+1)) :
    let R := rowSet G U a b
    (entry G U a b ix w = (fun _ => 0) ∧ charge G U a b B ix w = 0) ∨
    ∃ i, entry G U a b ix w = Maker.matrix R i ∧ charge G U a b B ix w = Maker.rhs R B i := by
  intro R
  let l := Emit.labels ix R
  have e (j : V) : entry G U a b ix w j =
      ∑ i, if w = l i then Maker.matrix R i j else 0 := by
    rw [entry,Emit.row_sum]
    apply sum_congr rfl
    rintro (i|S) _ <;> rfl
  have c : charge G U a b B ix w =
      ∑ i, if w = l i then Maker.rhs R B i else 0 := Emit.row_sum ..
  by_cases h : ∃ i, w = l i
  · obtain ⟨i,rfl⟩ := h
    have id (g : V ⊕ ↥R → ℚ) :
        (∑ j, if l i = l j then g j else 0) = g i := by
      simp only [EmbeddingLike.apply_eq_iff_eq,sum_ite_eq,mem_univ,↓reduceIte]
    exact .inr ⟨i,funext fun j => (e j).trans (id _),c.trans (id _)⟩
  have t : ∀ i, w ≠ l i := not_exists.mp h
  left
  exact ⟨funext fun j => (e j).trans (sum_eq_zero fun i _ => ite_eq_right (t i)),
    c.trans (sum_eq_zero fun i _ => ite_eq_right (t i))⟩

abbrev Tags (n : ℕ) := Fin n → Word (n+1)
def rows (l : Tags n) (i : Fin n) := entry G U a b ix (l i)
def bills (l : Tags n) (i : Fin n) := charge G U a b B ix (l i)

theorem restricted (l : Tags n) {x : V → ℚ} (h : Paths G U a b B x)
    (m : Small k (4*B)) :
    let A := rows G U a b ix l
    let c := bills G U a b B ix l
    LP.Primal A c x ∧ (∀ i j, UnitEntry (A i j)) ∧ ∀ i, Small k (c i) := by
  intro A c
  have t := pick_row G U a b B ix
  refine ⟨⟨h.1,fun i => ?_⟩,fun i j => ?_,fun i => ?_⟩
  · change ∑ j, entry G U a b ix (l i) j*x j ≤ charge G U a b B ix (l i)
    rcases t (l i) with ⟨f,g⟩|⟨r,f,g⟩
    · simp [f,g]
    rw [f,g]
    exact h.2 _
  · change UnitEntry (entry G U a b ix (l i) j)
    rcases t (l i) with ⟨f,_⟩|⟨r,f,_⟩
    · simp [f,UnitEntry]
    rw [f]
    exact entries _ _ _
  change Small k (charge G U a b B ix (l i))
  rcases t (l i) with ⟨_,g⟩|⟨r,_,g⟩
  · rw [g]; exact zero _
  rw [g]; exact (matrix_bound _ m).rhs _
end Directed.Potential
