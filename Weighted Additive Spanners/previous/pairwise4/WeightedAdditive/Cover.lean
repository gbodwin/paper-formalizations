import Mathlib.Algebra.BigOperators.Ring.Finset
import WeightedAdditive.Subset
open Finset
open scoped Classical
noncomputable section
namespace WA
variable {V : Type} {G : Graph V} {F H A B : Ed V} {Z Y : Finset V}
  {x y z : V} {a b c : ℝ} {i j d : ℕ}

variable {I : Type} [Fintype V]

/-- Greedy selection of a small root set. Remaining requests have bounded total degree. -/
theorem cover (N : I → Finset V) (P : Finset I) (a b : ℕ) :
    ∃ (R : Finset V) (T : Finset I), T ⊆ P ∧ b * #R ≤ a * #P ∧
      a * (∑ i ∈ T, #(N i)) ≤ Fintype.card V * b ∧
      ∀ i ∈ P, i ∉ T → ∃ r ∈ R, r ∈ N i := by
  by_cases h : ∀ r, a * #(P.filter fun i => r ∈ N i) ≤ b
  · refine ⟨∅,P,Subset.rfl,by simp,?_,fun _ hi hn => (hn hi).elim⟩
    have eq : ∑ i ∈ P, #(N i) = ∑ r : V, #(P.filter fun i => r ∈ N i) := by
      calc
        _ = ∑ i ∈ P, ∑ r : V, if r ∈ N i then 1 else 0 := by
          apply sum_congr rfl
          intro i _
          rw [← sum_filter]
          simp
        _ = _ := by
          rw [sum_comm]
          apply sum_congr rfl
          intro r _
          rw [← sum_filter]
          simp
    rw [eq,mul_sum]
    simpa using sum_le_card_nsmul univ (fun r => a * #(P.filter fun i => r ∈ N i)) b
      (fun r _ => h r)
  obtain ⟨r,hr⟩ := not_forall.mp h
  let Q := P.filter fun i => r ∈ N i
  have eq := card_sdiff_add_card_eq_card (show Q ⊆ P from filter_subset ..)
  have pos : 0 < #Q := Nat.pos_of_ne_zero fun hz => by
    change ¬ a * #Q ≤ b at hr
    simp [hz] at hr
  obtain ⟨R,T,sub,sz,ct,hits⟩ := cover N (P \ Q) a b
  refine ⟨insert r R,T,sub.trans sdiff_subset,?_,ct,?_⟩
  · apply (Nat.mul_le_mul_left b (card_insert_le r R)).trans
    have hq : b < a * #Q := Nat.lt_of_not_ge hr
    have hh := congrArg (a * ·) eq
    simp only [mul_add,mul_one] at hh ⊢
    omega
  intro i hi hn
  by_cases e : r ∈ N i
  · exact ⟨r,mem_insert_self ..,e⟩
  obtain ⟨s,hs,he⟩ := hits i (mem_sdiff.mpr ⟨hi,fun hq => e (mem_filter.mp hq).2⟩) hn
  exact ⟨s,mem_insert_of_mem hs,he⟩
termination_by #P
decreasing_by change #(P \ Q) < #P; omega

theorem sample (N : I → Finset V) (P : Finset I) (k : ℕ)
    (big : ∀ i ∈ P, Fintype.card V ≤ k * #(N i)) (hn : 0 < Fintype.card V) :
    ∃ (R : Finset V) (T : Finset I), T ⊆ P ∧ #R ≤ 512*k ∧ 512*#T ≤ #P ∧
      ∀ i ∈ P, i ∉ T → ∃ r ∈ R, r ∈ N i := by
  rcases P.eq_empty_or_nonempty with rfl|hp
  · exact ⟨∅,∅,by simp⟩
  obtain ⟨R,T,sub,sz,ct,hits⟩ := cover N P (512*k) #P
  rw [mul_comm (512*k)] at sz
  refine ⟨R,T,sub,Nat.le_of_mul_le_mul_left sz (card_pos.mpr hp),?_,hits⟩
  apply Nat.le_of_mul_le_mul_left _ hn
  calc
    _ = 512 * ∑ _i ∈ T, Fintype.card V := by simp; ring
    _ ≤ 512 * ∑ i ∈ T, k * #(N i) :=
      Nat.mul_le_mul_left _ (sum_le_sum fun i hi => big i (sub hi))
    _ ≤ _ := by rw [← mul_sum,← mul_assoc]; exact ct

omit [Fintype V] in
theorem batch {P : Finset I} {k : ℕ} {C : I → Ed V → Prop}
    (mono : ∀ i A B, A ⊆ B → C i A → C i B)
    (one : ∀ i ∈ P, ∃ A ⊆ G.E, #A ≤ k ∧ C i A) :
    ∃ H ⊆ G.E, #H ≤ #P*k ∧ ∀ i ∈ P, C i H := by
  induction P using Finset.induction_on with
  | empty => exact ⟨∅,by simp⟩
  | @insert i P hi ih =>
    obtain ⟨A,hA,sA,cA⟩ := one i (mem_insert_self ..)
    obtain ⟨B,hB,sB,cB⟩ := ih (fun i h => one i (mem_insert_of_mem h))
    refine ⟨A ∪ B,union_subset hA hB,?_,?_⟩
    · rw [card_insert_of_notMem hi,add_mul,one_mul]
      have := card_union_le A B
      omega
    intro j hj
    rcases mem_insert.mp hj with rfl|h
    · exact mono _ _ _ subset_union_left cA
    exact mono _ _ _ subset_union_right (cB _ h)

/-- Choose one exact outgoing step towards the root at every nonroot vertex. -/
theorem tree (G : Graph V) (r : V) :
    ∃ H ⊆ G.E, #H ≤ Fintype.card V ∧ ∀ x, Reach G x r → Can G H x r (dist G x r) := by
  let C := fun x (H : Ed V) => Reach G x r → x ≠ r → ∃ y, s(x,y) ∈ H ∧
    G.w s(x,y) + dist G y r ≤ dist G x r
  have one : ∀ x ∈ (univ : Finset V), ∃ A ⊆ G.E, #A ≤ 1 ∧ C x A := by
    intro x _
    by_cases hc : Reach G x r
    swap
    · exact ⟨∅,empty_subset _,by simp,fun e => (hc e).elim⟩
    by_cases h : x = r
    · exact ⟨∅,empty_subset _,by simp,fun _ hn => (hn h).elim⟩
    obtain ⟨_,_,_,p⟩ := geodesic ∅ hc
    generalize eq : dist G x r = a at p
    cases p with
    | nil => exact (h rfl).elim
    | @step _ y _ _ _ _ _ e q =>
      exact ⟨{_},singleton_subset_iff.mpr e,by simp,fun _ _ =>
        ⟨y,mem_singleton_self _,by linarith [q.lower]⟩⟩
  have mono : ∀ i (A B : Ed V), A ⊆ B → C i A → C i B := by
    intro i A B sub h he hi
    obtain ⟨y,e,t⟩ := h he hi
    exact ⟨y,sub e,t⟩
  obtain ⟨H,sub,sz,step⟩ := batch mono one
  refine ⟨H,sub,by simpa using sz,?_⟩
  intro x reach
  by_contra hx
  let bad := univ.filter fun y => Reach G y r ∧ ¬ Can G H y r (dist G y r)
  obtain ⟨u,hu,minu⟩ := exists_min_image bad (fun y => dist G y r)
    ⟨x,mem_filter.mpr ⟨mem_univ _,reach,hx⟩⟩
  obtain ⟨ru,fail⟩ := (mem_filter.mp hu).2
  apply fail
  by_cases h : u = r
  · subst u
    obtain ⟨_,_,_,p⟩ := geodesic H ru
    exact (Can.refl ..).weaken p.nn
  obtain ⟨v,e,le⟩ := step u (mem_univ _) ru h
  have good : Can G H v r (dist G v r) := by
    by_contra hv
    have rv : Reach G v r := ⟨_,(Can.edge (sub e) (sub e)).rev.add (exactRoute ru)⟩
    have := minu v (mem_filter.mpr ⟨mem_univ _,rv,hv⟩)
    linarith [G.pos _ (sub e)]
  exact ((Can.edge (sub e) e).add good).weaken le

theorem trees (G : Graph V) (R : Finset V) :
    ∃ H ⊆ G.E, #H ≤ #R * Fintype.card V ∧
      ∀ r ∈ R, ∀ x, Reach G x r → Can G H x r (dist G x r) :=
  batch (C := fun r H => ∀ x, Reach G x r → Can G H x r (dist G x r))
    (fun _ _ _ sub h x hr => (h x hr).mono sub) (fun r _ => tree G r)

end WA
