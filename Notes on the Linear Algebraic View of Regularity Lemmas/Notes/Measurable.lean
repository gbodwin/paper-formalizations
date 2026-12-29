import Notes.Regularity
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
namespace Notes.ContinuousCase
open MeasureTheory Finset
open scoped Classical unitInterval

abbrev Cell := {s : Set I // MeasurableSet s}
abbrev Block := Cell × Cell
abbrev H := Lp ℝ 2 (volume : Measure (I × I))
def region (p : Block) := p.1.val ×ˢ p.2.val
theorem meas (p : Block) : MeasurableSet (region p) := p.1.property.prod p.2.property

def ind (p : Block) : H := indicatorConstLp 2 (meas p) (measure_ne_top _ _) (1:ℝ)
def atoms : Set H := Set.range ind

theorem ind_dot (p q : Block) : inner ℝ (ind p) (ind q) = volume.real (region p ∩ region q) :=
  L2.real_inner_indicatorConstLp_one_indicatorConstLp_one _ _ _ _

theorem ind_sq (p : Block) : ‖ind p‖^2 = volume.real (region p) := by
  rw [← real_inner_self_eq_norm_sq,ind_dot,Set.inter_self]

theorem ind_bound (p : Block) : ‖ind p‖ ≤ 1 := by
  have h := (ind_sq p).trans_le measureReal_le_one
  nlinarith

def Sub (q p : Block) := q.1.val ⊆ p.1.val ∧ q.2.val ⊆ p.2.val

def ConstantOn (B : H) (p : Block) :=
  ∃ c : ℝ, ∀ q : Block, Sub q p → inner ℝ (ind q) B = c * volume.real (region q)

theorem restrict_block {B : H} {p q : Block} (h : ConstantOn B p) (hs : Sub q p) :
    ConstantOn B q := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c,fun t ht => hc t ⟨ht.1.trans hs.1,ht.2.trans hs.2⟩⟩

def Cover {ι : Type} (l : ι → Cell) := ∀ x : I, ∃! i, x ∈ (l i).val

def splitCell (s : Cell) (b : Bool) : Cell := if b then s else ⟨s.valᶜ,s.property.compl⟩
theorem split_cover (s : Cell) : Cover (splitCell s) := by
  intro x
  by_cases h : x ∈ s.val
  · exact ⟨true,by simp [splitCell,h],by intro y; cases y <;> simp [splitCell,h]⟩
  · exact ⟨false,by simp [splitCell,h],by intro y; cases y <;> simp [splitCell,h]⟩

variable {α β : Type}
def combine (l : α → Cell) (r : β → Cell) (i : α × β) : Cell :=
  ⟨(l i.1).val ∩ (r i.2).val, (l i.1).property.inter (r i.2).property⟩
theorem combine_cover {l : α → Cell} {r : β → Cell} (hl : Cover l) (hr : Cover r) :
    Cover (combine l r) := by
  intro x
  obtain ⟨i,hi,hi'⟩ := hl x
  obtain ⟨j,hj,hj'⟩ := hr x
  exact ⟨(i,j),⟨hi,hj⟩,fun k h => Prod.ext (hi' k.1 h.1) (hj' k.2 h.2)⟩

theorem one_atom (p : Block) (a : ℝ) (i j : Bool × Bool) :
    let l := combine (splitCell p.1) (splitCell p.2)
    ConstantOn (a • ind p) (l i,l j) := by
  intro l
  refine ⟨if i.1 ∧ j.2 then a else 0,fun q h => ?_⟩
  rw [real_inner_smul_right, ind_dot]
  have h1 : q.1.val ⊆ (splitCell p.1 i.1).val := h.1.trans Set.inter_subset_left
  have h2 : q.2.val ⊆ (splitCell p.2 j.2).val := h.2.trans Set.inter_subset_right
  split
  · rename_i ht
    rw [Set.inter_eq_self_of_subset_left]
    exact Set.prod_mono (by simpa [splitCell,ht.1] using h1) (by simpa [splitCell,ht.2] using h2)
  · rename_i ht
    have hd : Disjoint (region q) (region p) := by
      apply Set.disjoint_left.mpr
      intro z hz hz'
      have hi := h1 hz.1
      have hj := h2 hz.2
      apply ht
      constructor
      · by_contra hn
        simp [splitCell,hn,hz'.1] at hi
      · by_contra hn
        simp [splitCell,hn,hz'.2] at hj
    rw [Set.disjoint_iff_inter_eq_empty.mp hd]
    simp

theorem refinement {k : ℕ} {B : H} (h : Cost atoms k B) :
    ∃ (ι : Type) (_ : Fintype ι) (l : ι → Cell), Cover l ∧ Fintype.card ι ≤ 4^k ∧
      ∀ i j, ConstantOn B (l i,l j) := by
  induction h with
  | zero k =>
    refine ⟨Unit,inferInstance,fun _ => ⟨Set.univ,MeasurableSet.univ⟩,?_,?_,?_⟩
    · exact fun _ => ⟨(),Set.mem_univ _,fun _ _ => rfl⟩
    · simp
      exact Nat.one_le_pow _ _ (by decide)
    · exact fun _ _ => ⟨0,by simp⟩
  | @one a ha r =>
    obtain ⟨p,rfl⟩ := ha
    exact ⟨Bool × Bool,inferInstance,_,combine_cover (split_cover p.1) (split_cover p.2),
      by simp,one_atom p r⟩
  | @add i j a b _ _ ih jh =>
    obtain ⟨α,_,l,hl,cl,al⟩ := ih
    obtain ⟨β,_,r,hr,cr,ar⟩ := jh
    refine ⟨α × β,inferInstance,combine l r,combine_cover hl hr,?_,?_⟩
    · rw [Fintype.card_prod,pow_add]
      exact Nat.mul_le_mul cl cr
    intro u v
    obtain ⟨x,hx⟩ := restrict_block (al u.1 v.1)
      (show Sub (combine l r u,combine l r v) _ from ⟨Set.inter_subset_left,Set.inter_subset_left⟩)
    obtain ⟨y,hy⟩ := restrict_block (ar u.2 v.2)
      (show Sub (combine l r u,combine l r v) _ from ⟨Set.inter_subset_right,Set.inter_subset_right⟩)
    refine ⟨x+y,fun q hq => ?_⟩
    rw [inner_add_right,hx q hq,hy q hq,add_mul]
  | mono h _ ih =>
    obtain ⟨α,t,l,hl,cl,al⟩ := ih
    exact ⟨α,t,l,hl,cl.trans (Nat.pow_le_pow_right (by decide) h),al⟩

end Notes.ContinuousCase
