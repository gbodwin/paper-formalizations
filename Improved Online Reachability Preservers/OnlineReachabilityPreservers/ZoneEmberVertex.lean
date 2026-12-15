import OnlineReachabilityPreservers.ZoneEmberSuffix

/-! One vertex reserve provides later landings on every surviving path. The landings are absent from the entire retained family. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Ember
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p h D L : ℕ} {rows core : Fin p → List (Fin n)}
  {i j b : Fin p} {x y z w : Fin n} {l : List (Fin p)}
variable {W M K T s : ℕ}
open Dune Fork ShortFull

structure Hidden (rows out : Fin p → List (Fin n)) (L : ℕ) : Prop where
  sub : ∀ i, (out i).Sublist (rows i)
  supplied : ∀ j y, y ∈ out j → ∃ z : Fin L ↪ Fin n, ∀ t,
    Before rows j y (z t) ∧ ∀ i, z t ∉ out i

attribute [-instance] Nat.decidableForallFin in
theorem vertex (ss : ∀ i, (rows i).Nodup) (pos : 0 < L) :
    ∃ out, Hidden rows out L ∧
      4949*(∑ i, (rows i).length) ≤ 5000*(∑ i, (out i).length) + 4949*(p*(2000*L)) := by
  classical
  let mid := earlyPart rows L
  have nd (i) : (mid i).Nodup := (ss i).take
  let H := univ.filter fun j => 2000*L ≤ (rows j).length
  have get (j) : ∃ S : Fin (2*L) → Finset (Fin n), j ∈ H →
      (∀ t, (S t).card = 1000) ∧
      ∀ g : Fin n → Fin 100, L ≤ (hits S g).card →
        ∃ z : Fin L ↪ Fin n, ∀ l, g (z l) = 0 ∧ ∀ y ∈ mid j, Before rows j y (z l) := by
    by_cases on : j ∈ H
    · obtain ⟨s,a⟩ := suffix ss (mem_filter.mp (show j ∈ H from on)).2
      exact ⟨s,fun _ => a⟩
    exact ⟨fun _ => ∅, fun e => (on e).elim⟩
  choose S prop using get
  obtain ⟨g,bound⟩ := groups pos (fun v => (incident mid v).card) H
    (fun j => (mid j).length) S (fun j m => (prop j m).1)
  let f (j) : Fin 2 := if (hits (S j) g).card < L then 0 else 1
  obtain ⟨out,sub,off,avoid,pay⟩ :=
    crop nd univ (fun _ _ _ => mem_univ _) f (fun v => g v = 0)
  have live (j y) (on : y ∈ out j) : j ∈ H := by
    have len := List.length_pos_of_mem ((sub j).subset on)
    simp only [mid,earlyPart,List.length_take] at len
    exact mem_filter.mpr ⟨mem_univ _,by omega⟩
  refine ⟨out,⟨fun i => (sub i).trans (List.take_sublist ..),?_⟩,?_⟩
  · intro j y on
    have plenty : L ≤ (hits (S j) g).card :=
      le_of_not_gt fun e => List.ne_nil_of_mem on (off j (by simp [f,e]))
    obtain ⟨z,good⟩ := (prop j (live j y on)).2 g plenty
    exact ⟨z,fun t => ⟨(good t).2 _ ((sub j).subset on),fun i m => avoid i _ m (good t).1⟩⟩
  have totalH : (∑ j ∈ H, (mid j).length) ≤ ∑ j, (mid j).length :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have fee : (∑ j, if f j = 0 then (mid j).length else 0) =
      ∑ j ∈ H, if (hits (S j) g).card < L then (mid j).length else 0 := by
    rw [sum_filter]
    apply sum_congr rfl
    intro j _
    by_cases h : 2000*L ≤ (rows j).length
    · simp [f,h,ite_eq_left_iff]
    simp [mid,earlyPart,Nat.sub_eq_zero_of_le (le_of_not_ge h),h]
  have top : (∑ i, (rows i).length) ≤ (∑ i, (mid i).length) + p*(2000*L) := by
    simpa only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using
      sum_le_sum (s := univ) (fun i _ => show (rows i).length ≤ (mid i).length + 2000*L by
        simp only [mid,earlyPart,List.length_take];omega)
  rw [fee] at pay
  rw [total nd] at bound
  omega

end OnlineReachabilityPreservers.Detour.Ember
