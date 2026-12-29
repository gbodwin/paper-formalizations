import EpicFail.Blocking

/-! The greedy covering argument in Theorem 7.2. No computational bound is
asserted on the time to locate a violated constraint. -/
namespace EpicFail.Cover
variable {A : Type*} [DecidableEq A] {J F O P : Finset A} {n t d : ℕ}
  {R : Finset A → ℕ → Prop}

def Bounded (J : Finset A) (t : ℕ) (R : Finset A → ℕ → Prop) :=
  ∀ P d, R P d → P ⊆ J ∧ d ≤ P.card ∧ P.card ≤ t

def Feasible (R : Finset A → ℕ → Prop) (O : Finset A) :=
  ∀ P d, R P d → d ≤ (P ∩ O).card

inductive Trace (R : Finset A → ℕ → Prop) : ℕ → Finset A → Prop
  | init : Trace R 0 ∅
  | add {n : ℕ} {F P : Finset A} {d : ℕ} : Trace R n F → R P d → (P ∩ F).card < d →
      Trace R (n+1) (F ∪ P)

theorem full (h : Bounded J t R) : Feasible R J := by
  intro P d hp
  rw [Finset.inter_eq_left.mpr (h P d hp).1]
  exact (h P d hp).2.1

theorem charge (o : Feasible R O) (hp : R P d) (v : (P ∩ F).card < d) :
    (F ∩ O).card < ((F ∪ P) ∩ O).card := by
  obtain ⟨a,ha,hn⟩ := Finset.exists_mem_notMem_of_card_lt_card (v.trans_le (o P d hp))
  obtain ⟨haP,haO⟩ := Finset.mem_inter.mp ha
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset
    (Finset.inter_subset_inter Finset.subset_union_left (Finset.Subset.refl O))).mpr ?_)
  exact ⟨a,Finset.mem_inter.mpr ⟨Finset.mem_union_right _ haP,haO⟩,fun h =>
    hn (Finset.mem_inter.mpr ⟨haP,(Finset.mem_inter.mp h).1⟩)⟩

theorem bounds (h : Bounded J t R) (tr : Trace R n F) :
    F ⊆ J ∧ F.card ≤ t*n ∧ ∀ O, Feasible R O → n ≤ (F ∩ O).card := by
  induction tr with
  | init => simp
  | @add n F P d _ hp hv ih =>
    obtain ⟨hsub,hsize,hopt⟩ := ih
    obtain ⟨hj,_,ht⟩ := h P d hp
    refine ⟨Finset.union_subset hsub hj,?_,fun O ho => ?_⟩
    · rw [Nat.mul_succ]
      exact (Finset.card_union_le F P).trans (Nat.add_le_add hsize ht)
    · exact Nat.succ_le_of_lt ((hopt O ho).trans_lt (charge ho hp hv))

theorem finish (h : Bounded J t R) (tr : Trace R n F) :
    ∃ m S, Trace R m S ∧ Feasible R S := by
  suffices ∀ fuel n F, Trace R n F → J.card < n + fuel →
      ∃ m S, Trace R m S ∧ Feasible R S from this (J.card + 1) n F tr (by omega)
  intro fuel
  induction fuel with
  | zero =>
    intro n F tr hn
    have he := (bounds h tr).2.2 J (full h)
    have hu : (F ∩ J).card ≤ J.card := Finset.card_le_card Finset.inter_subset_right
    omega
  | succ fuel ih =>
    intro n F tr hn
    by_cases hc : Feasible R F
    · exact ⟨n,F,tr,hc⟩
    unfold Feasible at hc
    push Not at hc
    obtain ⟨P,d,hp,hv⟩ := hc
    exact ih _ _ (.add tr hp hv) (by omega)

/-- Termination, feasibility, iteration budget and approximation ratio. -/
theorem approximation (h : Bounded J t R) :
    ∃ S ⊆ J, Feasible R S ∧ ∃ n ≤ J.card, Trace R n S ∧
      ∀ O, Feasible R O → n ≤ O.card ∧ S.card ≤ t * O.card := by
  obtain ⟨n,S,tr,hs⟩ := finish h .init
  obtain ⟨sub,hsize,hopt⟩ := bounds h tr
  have le : ∀ O, Feasible R O → n ≤ O.card := fun O ho =>
    (hopt O ho).trans (Finset.card_le_card Finset.inter_subset_right)
  exact ⟨S,sub,hs,n,le J (full h),tr,fun O ho =>
    ⟨le O ho,hsize.trans (Nat.mul_le_mul_left t (le O ho))⟩⟩

end EpicFail.Cover
