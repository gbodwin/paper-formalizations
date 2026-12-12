import LightEFTSpanners.CorrectedTightRows

/-! An exact rational perturbation argument. Every finite system of
linear inequalities has a common positive step in a direction annihilating
the tight rows, provided that both signs of the direction are permitted. -/
namespace LightEFTSpanners.HalfSupport
open Finset
variable {A : Type*}

def Extreme (p : (A → ℚ) → Prop) (x : A → ℚ) :=
  ∀ y z, p y → p z → (∀ i, y i + z i = 2*x i) → ∀ i, y i = x i

theorem common_radius [Fintype A] (p : A → ℚ → Prop)
    (h : ∀ a, ∃ r : ℚ, 0 < r ∧ ∀ t : ℚ, |t| ≤ r → p a t) :
    ∃ r : ℚ, 0 < r ∧ ∀ t : ℚ, |t| ≤ r → ∀ a, p a t := by
  classical
  choose f hf hg using h
  by_cases hu : (univ : Finset A).Nonempty
  · obtain ⟨a,_,ha⟩ := exists_min_image univ f hu
    exact ⟨f a,hf a,fun t ht b => hg b t (ht.trans (ha b (mem_univ _)))⟩
  · exact ⟨1,zero_lt_one,fun _ _ a => (hu ⟨a,mem_univ _⟩).elim⟩

theorem slack_bound (s d : ℚ) (hs : 0 < s) :
    ∃ r : ℚ, 0 < r ∧ ∀ t : ℚ, |t| ≤ r → |t*d| ≤ s := by
  have hd := abs_nonneg d
  refine ⟨s / (|d|+1),div_pos hs (by linarith),?_⟩
  intro t ht
  rw [abs_mul]
  have hh := (le_div_iff₀ (by linarith : 0 < |d|+1)).mp ht
  linarith [abs_nonneg t]

variable {I U : Type*} {x : I → ℚ}

def Box (x : I → ℚ) := ∀ i, 0 ≤ x i ∧ x i ≤ 1
def shift (x d : I → ℚ) (t : ℚ) (i : I) := x i + t*d i

theorem box_radius [Fintype I] (hx : ∀ i, 0 < x i ∧ x i < 1) (d : I → ℚ) :
    ∃ r : ℚ, 0 < r ∧ ∀ t : ℚ, |t| ≤ r → Box (shift x d t) := by
  apply common_radius (fun i t => 0 ≤ shift x d t i ∧ shift x d t i ≤ 1)
  intro i
  obtain ⟨r,hr,h⟩ := slack_bound (min (x i) (1-x i)) (d i)
    (lt_min (hx i).1 (sub_pos.mpr (hx i).2))
  refine ⟨r,hr,fun t ht => ?_⟩
  obtain ⟨hl,hu⟩ := le_min_iff.mp (h t ht)
  unfold shift
  constructor
  · linarith [(abs_le.mp hl).1]
  · linarith [(abs_le.mp hu).2]

variable [Fintype I] {a b : I → U} {fixed : Finset U → ℚ} {k : ℚ}

theorem row_shift (a b : I → U) (x d : I → ℚ) (S : Finset U) (t : ℚ) :
    row a b (shift x d t) S = row a b x S + t*row a b d S := by
  simp only [row,shift,mul_add,sum_add_distrib,mul_sum]
  exact congrArg (_ + ·) (sum_congr rfl fun i _ => mul_left_comm _ _ _)

variable [Fintype U]

theorem cut_radius (h : Reaches a b fixed k x) (d : I → ℚ)
    (hd : ∀ S ∈ family a b fixed k x, row a b d S = 0) :
    ∃ r : ℚ, 0 < r ∧ ∀ t : ℚ, |t| ≤ r → Reaches a b fixed k (shift x d t) := by
  apply common_radius (fun S t => Touch a b S → k ≤ fixed S + row a b (shift x d t) S)
  intro S
  by_cases hc : Touch a b S
  · rcases (h S hc).eq_or_lt with he | hl
    · have hz := hd S (mem_family.mpr ⟨hc,he.symm⟩)
      exact ⟨1,zero_lt_one,fun t _ _ => by rw [row_shift,hz,mul_zero,add_zero,← he]⟩
    obtain ⟨r,hr,hh⟩ := slack_bound _ (row a b d S) (sub_pos.mpr hl)
    refine ⟨r,hr,fun t ht _ => ?_⟩
    rw [row_shift]
    linarith [(abs_le.mp (hh t ht)).1]
  · exact ⟨1,zero_lt_one,fun _ _ hh => (hc hh).elim⟩

theorem separates_of_extreme (hx : ∀ i, 0 < x i ∧ x i < 1)
    (h : Reaches a b fixed k x)
    (hv : Extreme (fun y => Box y ∧ Reaches a b fixed k y) x) :
    Separates a b (family a b fixed k x) := by
  intro d hd i
  obtain ⟨r,hr,hb⟩ := box_radius hx d
  obtain ⟨s,hs,hc⟩ := cut_radius h d hd
  let u := min r s
  have hu : 0 < u := lt_min hr hs
  have hp : |u| ≤ u := (abs_of_pos hu).le
  have hm : |-u| ≤ u := by rwa [abs_neg]
  have ok (t : ℚ) (ht : |t| ≤ u) :=
    And.intro (hb t (le_min_iff.mp ht).1) (hc t (le_min_iff.mp ht).2)
  have he := hv _ _ (ok u hp) (ok (-u) hm) (fun j => by unfold shift; ring) i
  have hz : u*d i = 0 := by unfold shift at he; linarith
  exact (mul_eq_zero.mp hz).resolve_left hu.ne'

end LightEFTSpanners.HalfSupport
