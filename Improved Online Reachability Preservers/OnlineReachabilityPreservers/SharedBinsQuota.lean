import OnlineReachabilityPreservers.SharedBinsOverflow

/-! Clip each color independently. The same assignment of colors
retains at least nine tenths of the sum of the capped set sizes. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.SharedBins
open Finset
variable {V I : Type*} [DecidableEq V] {r D : ℕ}

theorem clip (X : Finset V) (f : V → Fin r) (D : ℕ) :
    ∃ Y ⊆ X, (∀ b, load Y f b ≤ D) ∧ Y.card + waste X f D = X.card := by
  choose B sub cnt using fun b => exists_subset_card_eq
    (s := X.filter fun x => f x = b) (min_le_right D _)
  let Y := univ.biUnion B
  have part : Y ⊆ X := by
    intro x m
    obtain ⟨b,_,mb⟩ := mem_biUnion.mp m
    exact (mem_filter.mp (sub b mb)).1
  have eq (b) : load Y f b = min D (load X f b) := by
    have h : Y.filter (fun x => f x = b) = B b := by
      ext x
      constructor
      · intro m
        obtain ⟨a,_,ma⟩ := mem_biUnion.mp (mem_filter.mp m).1
        have ab := (mem_filter.mp (sub a ma)).2.symm.trans (mem_filter.mp m).2
        exact ab ▸ ma
      intro m
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨b,mem_univ _,m⟩,(mem_filter.mp (sub b m)).2⟩
    unfold load
    rw [h,cnt]
  refine ⟨Y,part,fun b => (eq b).trans_le (min_le_left ..),?_⟩
  rw [← total Y f,← total X f,waste,← sum_add_distrib]
  exact sum_congr rfl fun b _ => by rw [eq]; omega

variable [Fintype I] [Fintype V]

theorem tenth (X : I → Finset V) (pos : 0 < r) (big : 30 ≤ D)
    (fit : ∀ i, (X i).card ≤ r*D) :
    ∃ f : V → Fin r, 10*(∑ i, waste (X i) f D) ≤ ∑ i, (X i).card := by
  obtain ⟨f,ok⟩ := moment X pos
  have bound := sum_le_sum (s := univ) fun i _ => estimate (s := 5) (X i) f pos big (fit i)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at bound
  rw [sum_add_distrib,← mul_sum] at ok
  refine ⟨f,Nat.le_of_mul_le_mul_left ?_ pos⟩
  nlinarith only [bound,ok]

def score (X : I → Finset V) (support : Finset I) (capacity : ℕ) :=
  ∑ i ∈ support, min capacity (X i).card

theorem quota (X : I → Finset V) (support : Finset I) (pos : 0 < r) (big : 30 ≤ D) :
    ∃ (f : V → Fin r) (Y : I → Finset V), (∀ i, Y i ⊆ X i) ∧
      (∀ i, i ∉ support → Y i = ∅) ∧ (∀ i b, load (Y i) f b ≤ D) ∧
      9*score X support (r*D) ≤ 10*∑ i, (Y i).card := by
  classical
  let m (i) := if i ∈ support then min (r*D) (X i).card else 0
  choose B sub cnt using fun i => exists_subset_card_eq
    (s := X i) (show m i ≤ (X i).card by unfold m; split <;> omega)
  obtain ⟨f,cost⟩ := tenth B pos big (fun i => by rw [cnt]; unfold m; split <;> omega)
  choose Y part cap size using fun i => clip (B i) f D
  refine ⟨f,Y,fun i => (part i).trans (sub i),?_,cap,?_⟩
  · intro i no
    apply card_eq_zero.mp
    exact Nat.eq_zero_of_le_zero ((card_le_card (part i)).trans_eq ((cnt i).trans (by simp [m,no])))
  have mass : (∑ i, (B i).card) = score X support (r*D) := by
    simp only [cnt,m,score,← sum_filter,filter_mem_eq_inter,univ_inter]
  have totalY := sum_congr (s₁ := univ) rfl fun i _ => size i
  rw [sum_add_distrib] at totalY
  omega

end OnlineReachabilityPreservers.SharedBins
