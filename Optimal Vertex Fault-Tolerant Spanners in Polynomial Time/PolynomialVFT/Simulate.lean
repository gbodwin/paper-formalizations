import PolynomialVFT.Oracle
noncomputable section
namespace PolynomialVFT
open SimpleGraph Finset VFTSpanners
open scoped ENNReal
attribute [local instance] Classical.propDecidable
variable {V : Type} [DecidableEq V]

namespace Oracle
variable {I : Type} [Fintype I] (o : Oracle V) (S : I → Finset V)

/-- Actual query test, only on indices containing both endpoints. -/
def test (t d : ℕ) (z : I → o.State) (e : Sym2 V) :=
  hits S e ≤ d * count (fun i => e.toFinset ⊆ S i ∧
    ¬o.ask (z i) ((ends e).1,0) ((ends e).2,t) = true)

def represents (t : ℕ) (z : I → o.State) (E : Labels V) :=
  ∀ i, o.valid (z i) (nodes (S i) t) (arcs (S i) t E)

theorem same_test (t d : ℕ) {z : I → o.State} {E : Labels V}
    (h : o.represents S t z E) (e : Sym2 V) :
    o.test S t d z e ↔ fast S t d E e := by
  let u := (ends e).1
  let v := (ends e).2
  have he : s(u,v) = e := label e
  have hn := no_iff S t E u v
  rw [he] at hn
  unfold test fast
  rw [hn]
  suffices count (fun i => e.toFinset ⊆ S i ∧ ¬o.ask (z i) (u,0) (v,t) = true) =
      count (fun i => u ∈ S i ∧ v ∈ S i ∧ ¬Layer (edgeGraph E) (S i) t u v) by
    rw [← this]
  apply count_congr
  intro i
  rw [← he,Sym2.toFinset_mk_eq,insert_subset_iff,singleton_subset_iff,← and_assoc]
  apply and_congr_right
  rintro ⟨hu,hv⟩
  rw [o.answer _ _ _ _ _ (h i) (by simp [nodes,hu]) (by simp [nodes,hv])]
  exact not_congr ⟨project (by omega) hu,route (by omega)⟩

/-- Same sorted tail-first order as run. The second coordinate is the
incremental data structure state for each sample. -/
def simulate (t d : ℕ) : List (Sym2 V) → Labels V × (I → o.State)
  | [] => (∅,fun i => o.start (S i) t)
  | e::l =>
    let z := simulate t d l
    if o.test S t d z.2 e then
      (insert e z.1,fun i => o.update (S i) t (z.2 i) e)
    else z

def amortized (z : I → o.State) := ∑ i, o.charge (z i)

variable [Fintype V]

theorem init_sum (k : ℕ) (hk : 1 ≤ k) :
    o.amortized (fun i => o.start (S i) (2*k-1)) ≤ 8*k^2*∑ u, mass S {u} := by
  rw [squares,mul_sum]
  exact sum_le_sum fun i _ => (o.starts (S i) hk).2

theorem insert_sum (k : ℕ) (hk : 1 ≤ k) {z : I → o.State} {E : Labels V}
    (h : o.represents S (2*k-1) z E) (e : Sym2 V) :
    o.amortized (fun i => o.update (S i) (2*k-1) (z i) e) ≤
      o.amortized z + 8*k^2*mass S e.toFinset := by
  rw [mass_eq,mul_sum]
  unfold amortized
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => (o.updates _ _ _ hk (h i)).2

theorem invariant (k d : ℕ) (hk : 1 ≤ k) (l : List (Sym2 V)) (hl : l.Nodup) :
    let z := o.simulate S (2*k-1) d l
    z.1 = run (fast S (2*k-1) d) l ∧ o.represents S (2*k-1) z.2 z.1 ∧
    o.amortized z.2 ≤ 8*k^2*(∑ u, mass S {u}) + 8*k^2*∑ e ∈ z.1, mass S e.toFinset := by
  induction l with
  | nil =>
    simp only [simulate,run,sum_empty,mul_zero,add_zero]
    exact ⟨True.intro,fun i => (o.starts _ hk).1,o.init_sum S k hk⟩
  | cons e l ih =>
    obtain ⟨he,hl⟩ := List.nodup_cons.mp hl
    obtain ⟨h1,h2,h3⟩ := ih hl
    have h4 := o.same_test S (2*k-1) d h2 e
    have h5 := o.insert_sum S k hk h2 e
    have h6 := fun i => (o.updates _ _ e hk (h2 i)).1
    simp only [simulate,run,h4,h1] at h2 h3 h5 h6 ⊢
    split
    · have hne : e ∉ run (fast S (2*k-1) d) l :=
        fun h => he (List.mem_toFinset.mp (subset_run _ _ h))
      refine ⟨rfl,h6,?_⟩
      rw [sum_insert hne,mul_add]
      exact h5.trans (by omega)
    · rw [h1]
      exact ⟨rfl,h2,h3⟩
end Oracle
end PolynomialVFT
