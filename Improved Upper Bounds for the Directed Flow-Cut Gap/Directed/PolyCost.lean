import Directed.PolyGraph
namespace Directed.Poly
open Maker Height Finset Adaptive Fair Online
variable {V : Type} [Fintype V] [LinearOrder V] (G : V → V → Prop) [DecidableRel G]
    {B L : ℚ} {w : Family V} {r : ℕ}

def familyVolume (n : ℕ) (L : ℚ) :=
  let s := ceiling n L
  (s+1)*(width s ^ n + width s ^ Height.rows n)

theorem volume_le (R : Finset (Finset V)) (U : Finset V) (u : V → ℚ)
    (h : Small (coeffBits (Fintype.card V) L) (4*B)) :
    volume (V ⊕ ↥R) V (index R U B u) ≤ familyVolume (Fintype.card V) L := by
  refine (volume_bound _ _ (graph_stop R U u h)).trans ?_
  apply Nat.mul_le_mul_left
  rw [Nat.add_comm]
  apply Nat.add_le_add_left
  exact Nat.pow_le_pow_right (by unfold width; positivity) (row_count R)

theorem stage (h : Ready L (r+1) B w) (P : Finset (Pair V)) (U : Finset V) :
    charge G P U w B ≤ Fintype.card V^2 * familyVolume (Fintype.card V) L := by
  calc
    _ ≤ ∑ _j ∈ P, familyVolume (Fintype.card V) L :=
      sum_le_sum fun j _ => volume_le (rowSet G U j.1 j.2) U (w j) h.bound
    _ ≤ _ := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ (card_bound P)

theorem cost (L : ℚ) (C : ℕ) (t : Tape) :
    let n := Fintype.card V
    let v := policy G (charge G) L C t
    v.2 = (Online.run G L C t).2 ∧ v.1 ≤ steps n C*(n^2*familyVolume n L) := by
  have h : Limited (charge G) L (Fintype.card V^2*familyVolume (Fintype.card V) L) :=
    fun r => stage G r
  have e := policy_spec G h C
  exact ⟨(e.same t).trans ((run_spec G L C).same t).symm,e.bound t⟩

def digits (n : ℕ) (L : ℚ) := max (bits L) (power n L+1)
def Short (L : ℚ) (w : Family V) := ∀ j i, Small (digits (Fintype.card V) L) (w j i)

theorem selected_small (R : Finset (Finset V)) (U : Finset V) {u : V → ℚ}
    (h : Small (coeffBits (Fintype.card V) L) (4*B))
    (hu : ∀ j, Small (digits (Fintype.card V) L) (u j)) (j : V) :
    Small (digits (Fintype.card V) L) (best R U B u j) := by
  have e := graph_stop R U u h
  unfold index Height.stop at e
  unfold best Maker.solve
  split
  next ok =>
    rw [dite_eq_left ok] at e
    have mem := (mem_filter.mp (selected _ (Nat.find_spec (terminates ok.1 ok.2)))).1
    exact (grid_small (Fintype.mem_piFinset.mp mem j) e).mono (le_max_right ..)
  unfold seed
  split
  · exact hu _
  exact zero _

theorem proposal (h : Ready L (r+1) B w) (s : Short L w) (U : Finset V) :
    Short L (Maker.next G U B w) := by
  intro j x
  unfold Maker.next quick
  split
  · dsimp only
    split
    · dsimp only; split
      · split
        · exact one _
        exact zero _
      exact one _
    simp only [single]
    split
    · exact selected_small _ U h.bound (s j) _
    exact one _
  dsimp only
  split
  · exact zero _
  exact one _

def mass (n : ℕ) (L : ℚ) := n^2 * (n*(digits n L+1)+1)

omit [LinearOrder V] in
theorem total (h : Short L w) (P : Finset (Pair V)) (U : Finset V) :
    Small (mass (Fintype.card V) L) (weight P U w) :=
  (small_sum P (fun j => ∑ i ∈ U, w j i)
    (fun j _ => small_sum U (w j) (fun i _ => h j i))).mono
      (Nat.mul_le_mul (card_bound P) (Nat.add_le_add_right (Nat.mul_le_mul_right _ (card_le_univ U)) 1))
end Directed.Poly
