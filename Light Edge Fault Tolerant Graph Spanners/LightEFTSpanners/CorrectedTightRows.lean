import LightEFTSpanners.CorrectedTouchedCuts

/-! Equality of cut inequalities forces equality on each positive
edge. Consequently the cut identity holds even for signed directions.
Fixed costs account for the already purchased edges. -/
namespace LightEFTSpanners.HalfSupport
noncomputable section
open Finset
variable {U I : Type*} [Fintype I] {a b : I → U} {x : I → ℚ}
  {S T P Q : Finset U} {fixed : Finset U → ℚ} {k : ℚ}
attribute [local instance] Classical.propDecidable

def Fixed (fixed : Finset U → ℚ) :=
  ∀ ⦃S T P Q⦄, Dominates S T P Q → fixed P + fixed Q ≤ fixed S + fixed T

def Reaches (a b : I → U) (fixed : Finset U → ℚ) (k : ℚ) (x : I → ℚ) :=
  ∀ S, Touch a b S → k ≤ fixed S + row a b x S

def Tight (a b : I → U) (fixed : Finset U → ℚ) (k : ℚ) (x : I → ℚ) (S : Finset U) :=
  Touch a b S ∧ fixed S + row a b x S = k

theorem paired_row (a b : I → U) (d : I → ℚ) (S T : Finset U) :
    row a b d S + row a b d T =
    ∑ i, (mark (Cross S (a i) (b i)) + mark (Cross T (a i) (b i))) * d i := by
  simp only [row,add_mul,sum_add_distrib]

theorem dominates_row (h : Dominates S T P Q) (hx : ∀ i, 0 ≤ x i) :
    row a b x P + row a b x Q ≤ row a b x S + row a b x T := by
  rw [paired_row,paired_row]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h _ _) (hx i)

theorem tight_replacements (hfix : Fixed fixed) (hx : ∀ i, 0 < x i)
    (h : Reaches a b fixed k x) (hs : Tight a b fixed k x S) (ht : Tight a b fixed k x T)
    (hp : Touch a b P) (hq : Touch a b Q) (hd : Dominates S T P Q) :
    Tight a b fixed k x P ∧ Tight a b fixed k x Q ∧
      ∀ d, row a b d S + row a b d T = row a b d P + row a b d Q := by
  have hv := dominates_row (a:=a) (b:=b) hd (fun i => (hx i).le)
  have hw := hfix hd
  have hp' := h P hp
  have hq' := h Q hq
  have hs' := hs.2
  have ht' := ht.2
  refine ⟨⟨hp,by linarith⟩,⟨hq,by linarith⟩,?_⟩
  have he : row a b x S + row a b x T ≤ row a b x P + row a b x Q := by linarith
  rw [paired_row,paired_row] at he
  intro d
  rw [paired_row,paired_row]
  refine sum_congr rfl fun i _ => congrArg (· * d i) ?_
  refine le_antisymm (le_of_not_gt fun hn => not_lt_of_ge he ?_) (hd _ _)
  exact sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_right (hd _ _) (hx j).le)
    ⟨i,mem_univ _,mul_lt_mul_of_pos_right hn (hx i)⟩

variable [Fintype U] [DecidableEq U]

def family (a b : I → U) (fixed : Finset U → ℚ) (k : ℚ) (x : I → ℚ) :=
  univ.filter (Tight a b fixed k x)

omit [DecidableEq U] in
@[simp] theorem mem_family :
    S ∈ family a b fixed k x ↔ Tight a b fixed k x S := by simp [family]

theorem uncross_tight (hfix : Fixed fixed) (hx : ∀ i, 0 < x i)
    (h : Reaches a b fixed k x) : Uncross a b (family a b fixed k x) := by
  intro S hS T hT hconf
  have hs := mem_family.mp hS
  have ht := mem_family.mp hT
  obtain ⟨⟨hi,hu⟩,hl,hr⟩ := replacements hconf
  rcases touch_pair hs.1 ht.1 with ⟨hp,hq⟩ | ⟨hp,hq⟩
  · obtain ⟨hp',hq',he⟩ := tight_replacements hfix hx h hs ht hp hq (cut_pairs S T).1
    exact ⟨_,mem_family.mpr hp',_,mem_family.mpr hq',hi,hu,he⟩
  · obtain ⟨hp',hq',he⟩ := tight_replacements hfix hx h hs ht hp hq (cut_pairs S T).2
    exact ⟨_,mem_family.mpr hp',_,mem_family.mpr hq',hl,hr,he⟩

end
end LightEFTSpanners.HalfSupport
