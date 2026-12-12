import LightEFTSpanners.CorrectedResidualSearch

/-! A bounded search returns either a usable augmenting route or a
residual-closed set separating the specified endpoints. -/
namespace LightEFTSpanners.Flow
open Finset
variable {n : ℕ} (g : Residual n) (d : Search n) (t : V n)

theorem closed_fixed (h : Closed g d) : round g d = d := by
  apply Vector.ext
  intro i hi
  let u : V n := ⟨i,hi⟩
  change (round g d)[u.val] = d[u.val]
  rw [round_eq]
  cases he : d[u.val] with
  | some l => rfl
  | none =>
    have hh : first g d u = none := by
      apply List.find?_eq_none.mpr
      intro v _ hv
      rw [Bool.and_eq_true] at hv
      have hf := h u v hv.1 hv.2
      simp [Known,he] at hf
    rw [hh]
    rfl

theorem grows (h : ¬Closed g d) : (marked d).card < (marked (round g d)).card := by
  apply card_lt_card
  constructor
  · intro u hu
    exact mem_filter.mpr ⟨mem_univ _,known_mono g d u (mem_filter.mp hu).2⟩
  · intro hsub
    apply h
    intro u v he hv
    exact (mem_filter.mp (hsub (mem_filter.mpr
      ⟨mem_univ _,step_known g d u v he hv⟩))).2

theorem search_size (k : ℕ) :
    Closed g (search g t k) ∨ k+1 ≤ (marked (search g t k)).card := by
  induction k with
  | zero =>
    right
    exact card_pos.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,(search_consistent g t 0).1⟩⟩
  | succ k ih =>
    change Closed g (round g (search g t k)) ∨ k+1+1 ≤ (marked (round g (search g t k))).card
    by_cases h : Closed g (search g t k)
    · rw [closed_fixed g _ h]
      exact Or.inl h
    · exact Or.inr (Nat.lt_of_le_of_lt (ih.resolve_left h) (grows g _ h))

theorem search_closed : Closed g (search g t n) := by
  refine (search_size g t n).resolve_right ?_
  have h := card_le_univ (marked (search g t n))
  rw [Fintype.card_fin] at h
  exact Nat.not_succ_le_self _ ∘ (fun h' => h'.trans h)

def find (s : V n) := (search g t n)[s.val]

def separator := (marked (search g t n))ᶜ

theorem find_spec (s : V n) {xs : Arcs n} (h : find g t s = some xs) :
    Route g t s xs ∧ (xs.map Prod.fst).Nodup ∧ xs.length ≤ n := by
  obtain ⟨hr,hd,_⟩ := (search_consistent g t n).2 s xs h
  have hb := card_le_univ (xs.map Prod.fst).toFinset
  rw [List.toFinset_card_of_nodup hd,List.length_map,Fintype.card_fin] at hb
  exact ⟨hr,hd,hb⟩

theorem no_route (s : V n) (h : find g t s = none) :
    s ∈ separator g t ∧ t ∉ separator g t ∧
      ∀ u ∈ separator g t, ∀ v ∉ separator g t, g u v ≠ true := by
  have hm : ∀ a, a ∈ separator g t ↔ ¬ Known (search g t n) a := by
    intro a
    simp [separator,marked,Known]
  refine ⟨(hm s).mpr ?_,fun he => (hm t).mp he (search_consistent g t n).1,?_⟩
  · change ¬ (find g t s).isSome = true
    simp [h]
  · intro u hu v hv huv
    have hh : Known (search g t n) v := by
      by_contra hn
      exact hv ((hm v).mpr hn)
    exact (hm u).mp hu (search_closed g t u v huv hh)

end LightEFTSpanners.Flow
