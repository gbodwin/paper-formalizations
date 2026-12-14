import OnlineReachabilityPreservers.TerraceWidth

/-! For each vertex-class pair, choose between deleting all its
incidences and paying for the vertex once in that class. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Terrace
open Finset SharedBins
variable {p n : ℕ}

def tally (unit rent : ℕ) (tag : Fin p → ℕ) (X : Finset (Fin p)) :=
  ∑ c ∈ X.image tag, min rent (unit*(X.filter fun i => tag i = c).card)

theorem count (tag : Fin p → ℕ) (X : Finset (Fin p)) (s : Finset ℕ) :
    (∑ c ∈ X.image tag, if c ∈ s then (X.filter fun i => tag i = c).card else 0) =
      (X.filter fun i => tag i ∈ s).card := by
  have h : ∀ c ∈ X.image tag,
      (if c ∈ s then (X.filter fun i => tag i = c).card else 0) =
        ∑ i ∈ X.filter (fun i => tag i = c), if tag i ∈ s then 1 else 0 := by
    intro c _
    rw [sum_congr (s₁ := X.filter fun i => tag i = c) rfl
      (g := fun _ => if c ∈ s then (1:ℕ) else 0)
      (fun i hi => by rw [(mem_filter.mp hi).2])]
    split <;> simp_all
  rw [sum_congr rfl h,sum_fiberwise_of_maps_to
    (fun i m => mem_image.mpr ⟨i,m,rfl⟩),card_filter]

theorem choose (unit rent : ℕ) (tag : Fin p → ℕ) (X : Finset (Fin p)) :
    ∃ s : Finset ℕ, let Y := X.filter fun i => tag i ∈ s
      rent*(Y.image tag).card + unit*X.card ≤ tally unit rent tag X + unit*Y.card := by
  let C := X.image tag
  let d (c : ℕ) := (X.filter fun i => tag i = c).card
  let s := C.filter fun c => rent ≤ unit*d c
  let Y := X.filter fun i => tag i ∈ s
  have sub : Y.image tag ⊆ s := by
    intro c m
    obtain ⟨i,h,rfl⟩ := mem_image.mp m
    exact (mem_filter.mp h).2
  have all : (∑ c ∈ C, d c) = X.card := by
    simpa [C,d] using sum_fiberwise_of_maps_to (g := tag)
      (t := C) (s := X) (fun i m => mem_image.mpr ⟨i,m,rfl⟩) (fun _ => (1:ℕ))
  have takeS : (∑ c ∈ C, if c ∈ s then d c else 0) = Y.card := count tag X s
  refine ⟨s,?_⟩
  change rent*(Y.image tag).card + unit*X.card ≤ _ + unit*Y.card
  apply le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left rent (card_le_card sub)) _)
  rw [← all,← takeS,show s.card = ∑ c ∈ C, if rent ≤ unit*d c then 1 else 0 from card_filter ..,
    mul_sum,mul_sum,mul_sum,tally,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro c h
  change rent*(if rent ≤ unit*d c then 1 else 0)+unit*d c ≤
    min rent (unit*d c)+unit*(if c ∈ s then d c else 0)
  simp only [s,mem_filter,h,true_and]
  split <;> simp <;> omega

theorem tally_le (unit rent : ℕ) (tag : Fin p → ℕ) (X : Finset (Fin p)) (s : Finset ℕ) :
    tally unit rent tag X ≤ rent*s.card + unit*(X.filter fun i => tag i ∉ s).card := by
  let rest := X.image tag \ s
  have outside : (∑ c ∈ X.image tag, if c ∉ s then
      (X.filter fun i => tag i = c).card else 0) = (X.filter fun i => tag i ∉ s).card := by
    have e := count tag X rest
    have eq : X.filter (fun i => tag i ∈ rest) = X.filter (fun i => tag i ∉ s) :=
      filter_congr fun i h => by simp [rest,mem_image_of_mem tag h]
    rw [eq] at e
    exact Eq.trans (sum_congr rfl fun c h => by simp [rest,h]) e
  have size : ((X.image tag).filter fun c => c ∈ s).card ≤ s.card :=
    card_le_card fun c h => (mem_filter.mp h).2
  apply le_trans _ (Nat.add_le_add_right (Nat.mul_le_mul_left rent size) _)
  rw [← outside,card_filter,mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun c _ => by split_ifs <;> simp_all

end OnlineReachabilityPreservers.Terrace
