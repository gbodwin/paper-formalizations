import Directed.PolyFraction
namespace Directed.Poly
open Finset Height
variable {I J : Type} [Fintype I] [Fintype J]
    {A : I → J → ℚ} {b : I → ℚ} {d x : J → ℚ} {y : I → ℚ} {m : ℕ}

def flip (A : I → J → ℚ) (j : J) (i : I) := -A i j
def opp {K : Type} (v : K → ℚ) (i : K) := -v i

omit [Fintype J] in
theorem flip_dual : LP.Primal (flip A) (opp d) y ↔ LP.Dual A d y := by
  simp only [LP.Primal,LP.Dual,flip,opp,neg_mul,sum_neg_distrib,neg_le_neg_iff]

omit [Fintype I] in
theorem opp_dot (d x : J → ℚ) : dot (opp d) x = -dot d x := by
  simp [opp,dot,sum_neg_distrib]

theorem UnitEntry.neg {q : ℚ} (h : UnitEntry q) : UnitEntry (-q) := by
  rcases h with e|e|e <;> simp [UnitEntry,e]

theorem small_strong (hx : LP.Primal A b x) (hy : LP.Dual A d y)
    (ha : ∀ i j, UnitEntry (A i j)) (hb : ∀ i, Small m (b i)) (hd : ∀ j, Small m (d j)) :
    let n := Fintype.card J
    let e := radius (n+1) m
    ∃ u v, LP.Primal A b u ∧ LP.Dual A d v ∧ dot d u = dot b v ∧
      Compact e u ∧ Compact e v ∧ (supp v).card ≤ n := by
  intro n e
  obtain ⟨f,g,p,q,eq⟩ := LP.strong hx hy
  change dot d f = dot b g at eq
  have m1 (z) (h : LP.Primal A b z) : dot d z ≤ dot d f :=
    (LP.weak h q).trans_eq eq.symm
  have m2 (z) (h : LP.Primal (flip A) (opp d) z) :
      dot (opp b) z ≤ dot (opp b) g := by
    rw [opp_dot,opp_dot,neg_le_neg_iff,← eq]
    exact LP.weak p (flip_dual.mp h)
  obtain ⟨u,r,ue,ru⟩ := vertex p m1
  obtain ⟨v,s,ve,rv⟩ := vertex (flip_dual.mpr q) m2
  rw [opp_dot,opp_dot,neg_inj] at ve
  have size : (supp v).card ≤ n := sparse rv
  exact ⟨u,v,r,flip_dual.mp s,ue.trans (eq.trans ve.symm),
    compact_vertex ru r.1 (card_le_univ _) ha hb,
    compact_vertex rv s.1 size (fun j i => (ha i j).neg) (fun j => (hd j).neg),size⟩

omit [Fintype I] [Fintype J] in
theorem Compact.grid (h : Compact m x) (j : J) : x j ∈ Rational.grid (2^m) := by
  obtain ⟨den,hp,le,e⟩ := h
  obtain ⟨num,hn,eq⟩ := e j
  refine mem_biUnion.mpr ⟨num,mem_range.mpr (by omega),
    mem_image.mpr ⟨den-1,mem_range.mpr (by omega),?_⟩⟩
  rw [Nat.sub_add_cancel hp,eq]
end Directed.Poly
