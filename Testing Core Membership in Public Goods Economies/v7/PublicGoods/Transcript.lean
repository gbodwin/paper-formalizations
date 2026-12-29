import PublicGoods.ValueBarrier
set_option autoImplicit false
noncomputable section
open Set
namespace PublicGoods.ValueBarrier

theorem identical (x : Vec Unit) : ∃ r : ℝ, 0 < r ∧
    ∀ d (hd : bounded d), d ≤ r → (single d hd).u x = base.u x := by
  by_cases h : x () - 1/2 = 0
  · have he : x = center := by ext i; cases i; exact sub_eq_zero.mp h
    refine ⟨1,one_pos,fun d hd _ => ?_⟩
    ext i
    unfold base
    rw [he,centered,centered]
  exact ⟨_,abs_pos.mpr h,fun d hd hr => by
    ext i
    simp only [base,single,outside hr,outside (abs_nonneg _)]⟩

theorem center_box : center ∈ Box := by
  constructor <;> intro i <;> norm_num [center]

/-- The strategy can choose the next point from the whole history of
previous values, with no arithmetic or query-count restriction. -/
abbrev Policy := List ℝ → Bool ⊕ Vec Unit

inductive Halts (A : Policy) (E : Economy Unit) : List ℝ → Bool → Prop where
  | stop {l b} (h : A l = .inl b) : Halts A E l b
  | ask {l b x} (h : A l = .inr x) (tail : Halts A E (E.u x () :: l) b) : Halts A E l b

variable {A : Policy} {l : List ℝ} {b : Bool}

theorem same_transcript (h : Halts A base l b) :
    ∃ r : ℝ, 0 < r ∧ ∀ d (hd : bounded d), d ≤ r → Halts A (single d hd) l b := by
  induction h with
  | stop he => exact ⟨1,one_pos,fun _ _ _ => .stop he⟩
  | @ask l b x he _ ih =>
    obtain ⟨r,hr,ht⟩ := ih
    obtain ⟨s,hs,hu⟩ := identical x
    refine ⟨min r s,lt_min hr hs,fun d hd h => .ask he ?_⟩
    rw [hu d hd (le_min_iff.mp h).2]
    exact ht d hd (le_min_iff.mp h).1

theorem no_value_decider (A : Policy) :
    ¬ ((∀ E : Economy Unit, ∃ b, Halts A E [] b) ∧
       (∀ E : Economy Unit, ∀ b, Halts A E [] b → (b = true ↔ E.Core center))) := by
  rintro ⟨total,correct⟩
  obtain ⟨b,hb⟩ := total base
  have yes := (correct base b hb).mpr stable
  obtain ⟨r,hr,ht⟩ := same_transcript hb
  let d := min r (1/2)
  have hp : 0 < d := lt_min hr (by norm_num)
  have hd : bounded d := ⟨hp.le,min_le_right _ _⟩
  exact blocked hd hp ((correct _ _ (ht d hd (min_le_left _ _))).mp yes)

end PublicGoods.ValueBarrier

