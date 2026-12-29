import Notes

/-! Black-box checks using different descriptions of the budgets, norms and counts.
Nothing in Notes imports this file. -/

noncomputable section
namespace Fidelity
open Finset Notes
open scoped Classical

section CostTest
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

def combine {C : Set E} (l : List (ℝ × C)) : E :=
  (l.map fun z => z.1 • z.2.val).sum

theorem cost_iff {C : Set E} {k : ℕ} {A : E} :
    Cost C k A ↔ ∃ l : List (ℝ × C), l.length ≤ k ∧ combine l = A := by
  constructor
  · intro h
    induction h with
    | zero => exact ⟨[],by simp,by simp [combine]⟩
    | @one a ha r => exact ⟨[(r,⟨a,ha⟩)],le_rfl,by simp [combine]⟩
    | add _ _ ih jh =>
      obtain ⟨s,hs,rfl⟩ := ih
      obtain ⟨t,ht,rfl⟩ := jh
      exact ⟨s++t,by rw [List.length_append]; exact Nat.add_le_add hs ht,
        by simp [combine,List.sum_append]⟩
    | mono h _ ih =>
      obtain ⟨l,hl,rfl⟩ := ih
      exact ⟨l,hl.trans h,rfl⟩
  · rintro ⟨l,h,rfl⟩
    apply Cost.mono h
    clear h
    induction l with
    | nil => exact .zero _
    | cons a l ih =>
      rw [List.length_cons, Nat.add_comm]
      change Cost C _ (a.1 • a.2.val + combine l)
      exact .add (.one a.2.property _) ih

theorem all_directions (g : Geometry E) (b : Budget E) (R : E) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    g.restricted b k R ≤ t ↔ ∀ M, b.fits k M → |g.dot M R| ≤ t * g.size M := by
  constructor
  · exact fun h M hm => (g.test b hm R).trans (mul_le_mul_of_nonneg_right h (g.size_nn M))
  intro h
  refine csSup_le ⟨_,g.zero_mem b k R⟩ ?_
  rintro _ ⟨M,hm,he,rfl⟩
  have hh := h M hm
  rw [g.comm, he,abs_of_nonneg (g.nn M),← g.size_sq] at hh
  nlinarith

end CostTest

variable {V W : Type*} [Fintype V] [Fintype W]

theorem singletons (A : Mat V W) : Cut (Fintype.card V * Fintype.card W) A := by
  let f (p : V × W) := A p.1 p.2 • box {p.1} {p.2}
  have he : ∑ p : V × W, f p = A := by
    ext x y
    rw [Matrix.sum_apply,sum_eq_single_of_mem (x,y) (mem_univ _)]
    · simp [f,box]
    intro q _ ne
    have hh : ¬ (x = q.1 ∧ y = q.2) := fun h => ne (Prod.ext h.1.symm h.2.symm)
    simp [f,box,hh]
  have h := cost_sum (boxes V W) univ f (fun p _ => cut_one _ _ _)
  rw [he,card_univ,Fintype.card_prod] at h
  exact h

def cutrank (A : Mat V W) := Nat.find (show ∃ k, Cut k A from ⟨_,singletons A⟩)

theorem rank_iff (A : Mat V W) (k : ℕ) : cutrank A ≤ k ↔ Cut k A :=
  ⟨fun h => Cost.mono h (Nat.find_spec (show ∃ j, Cut j A from ⟨_,singletons A⟩)),fun h => Nat.find_min' (show ∃ j, Cut j A from ⟨_,singletons A⟩) h⟩

theorem top_cut_as_tests (A : Mat V W) {e : ℝ} (he : 0 < e) (k : ℕ) (hk : 0 < k) :
    ∃ B : Mat V W, (cutrank B : ℝ) < k / e^2 ∧
      ∀ M : Mat V W, cutrank M ≤ k →
        |∑ x, ∑ y, M x y * (A x y - B x y)| ≤ e * F A * F M := by
  obtain ⟨j,hj,B,hb,h⟩ := theorem5 A he hk
  exact ⟨B,lt_of_le_of_lt (Nat.cast_le.mpr ((rank_iff B j).mpr hb)) hj,
    fun M hm => (all_directions (frob V W) (atomic (boxes V W)) (A-B) k
      (mul_nonneg he.le (Geometry.size_nn ..))).mp h M ((rank_iff M k).mp hm)⟩

theorem top_rank_as_tests (A : Mat V W) {e : ℝ} (he : 0 < e) (k : ℕ) (hk : 0 < k) :
    ∃ B : Mat V W, (B.rank : ℝ) < k / e^2 ∧
      ∀ M : Mat V W, M.rank ≤ k →
        |∑ x, ∑ y, M x y * (A x y - B x y)| ≤ e * F A * F M := by
  obtain ⟨B,hb,h⟩ := theorem2 A he hk
  exact ⟨B,hb,(all_directions (frob V W) (linear V W) (A-B) k
    (mul_nonneg he.le (Geometry.size_nn ..))).mp h⟩

theorem zero_impossible (B : Mat V W) (e : ℝ) : ¬ (cutrank B : ℝ) < 0 / e^2 := by
  simp

omit [Fintype V] in
theorem ordered_edges (G : SimpleGraph V) (S T : Finset V) :
    rect (adj G) S T = (((S ×ˢ T).filter fun p => G.Adj p.1 p.2).card : ℝ) := by
  rw [← sum_boole,sum_product]
  simp [rect,adj,SimpleGraph.adjMatrix_apply]

theorem graph_estimator (G : SimpleGraph V) [Nonempty V] {e : ℝ} (he : 0 < e) :
    ∃ P : Parts V, Partition P ∧ (P.card : ℝ) ≤ (4:ℝ) ^ (1/e^2 : ℝ) ∧
      ∃ c : Pair V → ℝ, ∀ S T : Finset V,
        |(((S ×ˢ T).filter fun p => G.Adj p.1 p.2).card : ℝ) -
          ∑ U ∈ P, ∑ D ∈ P, c (U,D) * (U ∩ S).card * (D ∩ T).card| <
              e * (Fintype.card V : ℝ)^2 := by
  obtain ⟨P,hp,hc,c,h⟩ := theorem7 G he
  refine ⟨P,hp,hc,c,fun S T => ?_⟩
  simpa only [ordered_edges,estimate,sum_product] using h S T

theorem exceptional_complement (Q : Parts V) (x : V) :
    x ∈ leftover Q ↔ ∀ U ∈ Q, x ∉ U := by simp [leftover]

theorem empty_strict_error (e : ℝ) (a : ℝ) :
    ¬ |a| < e * (Fintype.card Empty : ℝ)^2 := by simp

end Fidelity
