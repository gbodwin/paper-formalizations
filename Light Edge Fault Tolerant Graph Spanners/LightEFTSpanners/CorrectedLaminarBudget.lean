import LightEFTSpanners.CorrectedLaminarShares

/-! Tight cuts have integral crossing weight. Subtracting all proper
descendants proves integrality at a single node. Each contributing
node therefore costs at least one, and a maximal cut loses the pair
share of some edge. -/
namespace LightEFTSpanners.HalfSupport
noncomputable section
open Finset
variable {U I : Type*} [Fintype I]
attribute [local instance] Classical.propDecidable

def Integral (r : ℚ) := ∃ k : ℤ, r = k

theorem integral_sub {x y : ℚ} (hx : Integral x) (hy : Integral y) : Integral (x-y) := by
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨j,rfl⟩ := hy
  exact ⟨i-j,by push_cast; rfl⟩

theorem integral_sum {A : Type*} {S : Finset A} {f : A → ℚ}
    (h : ∀ a ∈ S, Integral (f a)) : Integral (∑ a ∈ S, f a) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨i,hi⟩ := h a (mem_insert_self ..)
    obtain ⟨j,hj⟩ := ih (fun b hb => h b (mem_insert_of_mem hb))
    exact ⟨i+j,by rw [sum_insert ha,hi,hj,Int.cast_add]⟩

theorem integral_mark (p : Prop) : Integral (mark p) := by
  unfold mark
  split
  · exact ⟨1,by simp⟩
  · exact ⟨0,by simp⟩

theorem positive_integral {r : ℚ} (hr : 0 < r) (h : Integral r) : 1 ≤ r := by
  obtain ⟨k,rfl⟩ := h
  have hk : 0 < k := by exact_mod_cast hr
  exact_mod_cast (show 1 ≤ k by omega)

def supported (a b : I → U) (x : I → ℚ) (L : Finset (Finset U)) :=
  L.filter (fun S => 0 < credit a b x L S)

variable {a b : I → U} {x : I → ℚ} {L : Finset (Finset U)} {S : Finset U}

theorem integral_credit [DecidableEq U] (hl : Laminar L)
    (hi : ∀ T ∈ L, Integral (row a b x T)) (hs : S ∈ L) :
    Integral (credit a b x L S) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have hall : Integral (∑ T ∈ below L S, credit a b x L T) := by
      rw [subtree_credit hl hs]
      obtain ⟨i,he⟩ := integral_sum (S:=(univ : Finset I))
        (f:=fun j => mark (a j ∈ S ∧ b j ∈ S)) (fun _ _ => integral_mark _)
      obtain ⟨j,hj⟩ := hi S hs
      exact ⟨i+j,by rw [he,hj,Int.cast_add]⟩
    have hrest : Integral (∑ T ∈ (below L S).erase S, credit a b x L T) := by
      apply integral_sum
      intro T ht
      obtain ⟨hne,hm⟩ := mem_erase.mp ht
      obtain ⟨ht',hle⟩ := mem_filter.mp hm
      exact ih T (Finset.ssubset_iff_subset_ne.mpr ⟨hle,hne⟩) ht'
    have hmem : S ∈ below L S := mem_filter.mpr ⟨hs,Subset.rfl⟩
    have h := integral_sub hall hrest
    rwa [← add_sum_erase _ _ hmem,add_sub_cancel_right] at h

theorem count_supported [DecidableEq U] (hl : Laminar L) (hx : Active x)
    (hi : ∀ T ∈ L, Integral (row a b x T)) :
    ((supported a b x L).card:ℚ) ≤ ∑ S ∈ L, credit a b x L S := by
  calc
    _ = ∑ _S ∈ supported a b x L, (1:ℚ) := by simp
    _ ≤ ∑ S ∈ supported a b x L, credit a b x L S := by
      apply sum_le_sum
      intro T ht
      obtain ⟨hmem,hp⟩ := mem_filter.mp ht
      exact positive_integral hp (integral_credit hl hi hmem)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => credit_nonneg hx

theorem strict_budget {u v : U} {r : ℚ} (hr : 0 < r ∧ 2*r < 1)
    (h : ¬ ∃ T ∈ L, Owns L T u v) :
    ∑ S ∈ L, share L S u v r < 1 := by
  simp only [share,sum_add_distrib,← sum_mul,owners_sum L L Subset.rfl,
    show mark (∃ T ∈ L, Owns L T u v) = 0 from ite_eq_right h]
  have h1 := mul_le_mul_of_nonneg_right (mark_le_one (∃ T ∈ L, Owns L T u u)) hr.1.le
  have h2 := mul_le_mul_of_nonneg_right (mark_le_one (∃ T ∈ L, Owns L T v v)) hr.1.le
  linarith

theorem small_support [DecidableEq U] (hl : Laminar L) (hx : Active x)
    (hi : ∀ T ∈ L, Integral (row a b x T)) (hne : L.Nonempty)
    (hc : ∀ T ∈ L, ∃ i, Cross T (a i) (b i)) :
    (supported a b x L).card < Fintype.card I := by
  obtain ⟨S,hs,hmax⟩ := exists_max_image L Finset.card hne
  obtain ⟨i,he⟩ := hc S hs
  have hn : ¬ ∃ T ∈ L, Owns L T (a i) (b i) := by
    rintro ⟨T,ht,ha,hb,_⟩
    rcases hl S hs T ht with h | h | h
    · have heq := eq_of_subset_of_card_le h (hmax T ht)
      subst T
      rcases he with h | h
      · exact h.2 hb
      · exact h.2 ha
    · rcases he with he | he
      · exact he.2 (h hb)
      · exact he.2 (h ha)
    · rcases he with he | he
      · exact disjoint_left.mp h he.1 ha
      · exact disjoint_left.mp h he.1 hb
  have hlt : ∑ S ∈ L, credit a b x L S < (Fintype.card I:ℚ) := by
    unfold credit
    rw [sum_comm]
    calc
      _ < ∑ _j : I, (1:ℚ) := sum_lt_sum (fun j _ => budget (hx j) _ _ _)
        ⟨i,mem_univ _,strict_budget (hx i) hn⟩
      _ = _ := by simp
  exact_mod_cast (count_supported hl hx hi).trans_lt hlt

end
end LightEFTSpanners.HalfSupport
