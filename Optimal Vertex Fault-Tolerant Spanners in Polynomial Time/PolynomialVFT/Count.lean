import PolynomialVFT.Greedy
import Mathlib.Algebra.BigOperators.Ring.Finset

noncomputable section
namespace PolynomialVFT
open SimpleGraph Finset VFTSpanners
open scoped ENNReal
attribute [local instance] Classical.propDecidable
variable {V : Type} [DecidableEq V]

/-- Edges that survived the sample and received its NO vote on arrival. -/
def kept (T : Test V) (t : ℕ) (S : Finset V) (l : List (Sym2 V)) :=
  (run T l).filter (fun e => Votes t S (before T e l) e)

theorem kept_girth (T : Test V) (t : ℕ) (S : Finset V) (l : List (Sym2 V)) :
    HighGirth (edgeGraph (kept T t S l)) (t+1) := by
  induction l with
  | nil =>
    intro a p hp
    cases p with
    | nil => exact (hp.ne_nil rfl).elim
    | cons h p => simp [kept,run,edgeGraph] at h
  | cons e l ih =>
    intro a p hp
    have old : ∀ d ∈ p.edges, d ≠ e → d ∈ (edgeGraph (kept T t S l)).edgeSet := by
      intro d hd hne
      obtain ⟨hm,hnd⟩ := (mem_edgeGraph _ _).mp (p.edges_subset_edgeSet hd)
      obtain ⟨hr,hv⟩ := mem_filter.mp hm
      rw [run] at hr
      refine (mem_edgeGraph _ _).mpr ⟨mem_filter.mpr ⟨?_,?_⟩,hnd⟩
      · split at hr
        · exact (mem_insert.mp hr).resolve_left hne
        · exact hr
      · simpa only [before,hne,↓reduceIte] using hv
    by_cases he : e ∈ p.edges
    · by_contra! hlen
      obtain ⟨u,v,huv,q,hq,heq,_⟩ := cycle_complement p hp he
      have hv := (mem_filter.mp ((mem_edgeGraph _ _).mp (p.edges_subset_edgeSet he)).1).2
      simp only [before,↓reduceIte] at hv
      have hm : ∀ d ∈ q.edges, d ∈ kept T t S l :=
        fun d hd => ((mem_edgeGraph _ _).mp (old d (heq d hd).1 (heq d hd).2)).1
      have hall : ∀ d ∈ q.edges, d ∈ (edgeGraph (run T l)).edgeSet := by
        intro d hd
        exact (mem_edgeGraph _ _).mpr ⟨(mem_filter.mp (hm d hd)).1,
          (edgeGraph _).not_isDiag_of_mem_edgeSet (p.edges_subset_edgeSet (heq d hd).1)⟩
      apply hv.2
      refine ⟨v,u,Sym2.eq_swap.trans huv.symm,q.transfer _ hall,?_,by simpa using
        (show q.length ≤ t by omega)⟩
      intro x hx
      have hx' : x ∈ q.support := by simpa using hx
      rcases Walk.mem_support_iff_exists_mem_edges.mp hx' with rfl | ⟨d,hd,hx⟩
      · exact hv.1 (by simp [huv,Sym2.toFinset_mk_eq])
      · exact (mem_filter.mp (hm d hd)).2.1 (by simpa using hx)
    · have hall := fun d (hd : d ∈ p.edges) => old d hd (fun h => he (h ▸ hd))
      simpa using ih a (p.transfer _ hall) (hp.transfer hall)

variable [Fintype V]

theorem kept_bound (G : SimpleGraph V) (w : Sym2 V → ℝ) (T : Test V)
    (k : ℕ) (hk : 1 ≤ k) (S : Finset V) :
    (kept T (2*k-1) S (greedyInput G w)).card ^ k ≤ 2^k * S.card^(k+1) := by
  let E := kept T (2*k-1) S (greedyInput G w)
  let H := edgeGraph E
  let J := prunedGraph H (S : Set V) ((∅ : Finset (V × Sym2 V)) : Set (V × Sym2 V))
  have heq : H.edgeFinset = E := by
    ext e
    rw [mem_edgeFinset, show H = edgeGraph E from rfl,mem_edgeGraph]
    exact and_iff_left_of_imp fun he => G.not_isDiag_of_mem_edgeFinset
      (mem_edgeFinset.mpr (input_mem (mem_filter.mp he).1))
  have hcard : J.edgeFinset.card = E.card := by
    have h := card_pruned_edgeFinset H ∅ S
    rw [heq] at h
    have hr : retainedEdges E ∅ S = E := by
      ext e
      rw [mem_retainedEdges]
      exact ⟨fun h => h.1,fun h => ⟨h,(mem_filter.mp h).2.1,by simp⟩⟩
    rw [hr] at h
    exact h
  have hg : HighGirth H (2*k) := by
    have h := kept_girth T (2*k-1) S (greedyInput G w)
    rw [show 2*k-1+1 = 2*k by omega] at h
    exact h
  have hj : HighGirth J (2*k) := by
    have h : J = H.induce (S : Set V) := by
      ext x y
      simp [J,prunedGraph]
    rw [h]
    exact hg.induce _
  have h := moore_edge_bound J k hk hj
  rw [hcard] at h
  simpa [E] using h

omit [Fintype V] [DecidableEq V] in
theorem double_count {A I : Type} [Fintype I] [Nonempty I] (E : Finset A)
    (P : A → I → Prop) (d : ℕ)
    (h : ∀ e ∈ E, Fintype.card I ≤ d * (univ.filter (P e)).card) :
    ∃ i, E.card ≤ d * (E.filter (fun e => P e i)).card := by
  obtain ⟨j,_,hj⟩ := exists_max_image univ
    (fun i => (E.filter (fun e => P e i)).card) univ_nonempty
  refine ⟨j, Nat.le_of_mul_le_mul_left ?_ (Fintype.card_pos (α := I))⟩
  calc
    _ = ∑ _ ∈ E, Fintype.card I := by simp [Nat.mul_comm]
    _ ≤ ∑ e ∈ E, d * (univ.filter (P e)).card := sum_le_sum h
    _ = ∑ i : I, d * (E.filter (fun e => P e i)).card := by
      simp only [card_eq_sum_ones,sum_filter,← mul_sum]
      rw [sum_comm]
    _ ≤ ∑ _ : I, d * (E.filter (fun e => P e j)).card :=
      sum_le_sum (fun i hi => Nat.mul_le_mul_left _ (hj i hi))
    _ = _ := by simp

theorem size_of_votes {I : Type} [Fintype I] [Nonempty I]
    (G : SimpleGraph V) (w : Sym2 V → ℝ) (T : Test V) (k f A B : ℕ)
    (hk : 1 ≤ k) (hf : 1 ≤ f) (S : I → Finset V)
    (hs : ∀ i, f * (S i).card ≤ A * Fintype.card V)
    (h : ∀ e ∈ run T (greedyInput G w), Fintype.card I ≤ B*f^2 *
      (univ.filter fun i => Votes (2*k-1) (S i) (before T e (greedyInput G w)) e).card) :
    (output G w T).edgeFinset.card^k ≤ (2*B*A^2)^k*f^(k-1)*(Fintype.card V)^(k+1) := by
  rw [label_eq]
  obtain ⟨i,hi⟩ := double_count _ (fun e i => Votes (2*k-1) (S i)
    (before T e (greedyInput G w)) e) _ h
  let M := (kept T (2*k-1) (S i) (greedyInput G w)).card
  have hm : M^k ≤ 2^k * (S i).card^(k+1) := kept_bound G w T k hk _
  have hd : (run T (greedyInput G w)).card ≤ B*f^2*M := hi
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (show 0 < f by omega) (k+1))
  calc
    _ ≤ f^(k+1) * (B*f^2*M)^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd _)
    _ ≤ f^(k+1) * ((B*f^2)^k * (2^k*(S i).card^(k+1))) := by
      rw [mul_pow (B*f^2)]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hm)
    _ = (2*B)^k * f^(2*k) * (f*(S i).card)^(k+1) := by ring
    _ ≤ (2*B)^k * f^(2*k) * (A*Fintype.card V)^(k+1) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hs i) _)
    _ ≤ (2*B)^k * f^(2*k) * (A^(2*k)*Fintype.card V^(k+1)) := by
      rw [mul_pow A]
      apply Nat.mul_le_mul_left
      apply Nat.mul_le_mul_right
      by_cases ha : A = 0
      · simp [ha]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    _ = _ := by
      have he : f^(2*k) = f^(k+1) * f^(k-1) := by rw [← pow_add]; congr 1; omega
      rw [he]
      ring

end PolynomialVFT
