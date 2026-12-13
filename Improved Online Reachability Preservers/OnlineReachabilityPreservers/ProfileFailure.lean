import OnlineReachabilityPreservers.ProfileGain
import OnlineReachabilityPreservers.ProfileAxis

/-! A necessary limiting shape of the indexed maxima if constant
retention fails. No uniform lower or upper estimate is assumed. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Profile
open Finset
variable {k N P M t C D : ℕ}

private theorem weaken (good : RowBand.Clean N P k M C) (le : C ≤ D) :
    RowBand.Clean N P k M D := by
  obtain ⟨v,hv,q,hq,out,ss,ok,lower,upper,caps⟩ := good
  exact ⟨v,hv,q,hq,out,ss,ok,lower.trans (Nat.mul_le_mul_right _ le),upper,caps⟩

/-- The same maximizer works for all interior pairs at the chosen
resolution. Both the density and required loss can be arbitrarily large. -/
def Failure (k t : ℕ) : Prop :=
  ∃ N P : ℕ, 0 < N ∧ 0 < P ∧ ∃ paths : Fin P → List (Fin N),
    (∀ i, (paths i).Nodup) ∧ localOrderAdmissible true k paths ∧
    let M := ∑ i, (paths i).length
    Bound true k N P M ∧ t*max N P < M ∧ ¬ RowBand.Clean N P k M t ∧
    (∃ A ≤ M, Grid true k N P M t A) ∧
    (6 ≤ k → k ≤ 8 → Axis k N P M t)

theorem failure (bad : ¬ ∃ C, RowBand.Indexed k C) (pt : 0 < t) : Failure k t := by
  let L := max t (max (loss t) (t*RowBand.loss k (t*t)))
  have tl : t ≤ L := le_max_left ..
  have gl : loss t ≤ L := (le_max_left ..).trans (le_max_right ..)
  have al : t*RowBand.loss k (t*t) ≤ L := (le_max_right ..).trans (le_max_right ..)
  have neg : ¬ RowBand.Indexed k L := fun h => bad ⟨L,h⟩
  unfold RowBand.Indexed at neg
  push Not at neg
  obtain ⟨N,P,hn,hp,miss⟩ := neg
  obtain ⟨paths,ss,ok,top,dense,long⟩ := localOrderExtremal_isDense N P k true hn hp
  let M := ∑ i, (paths i).length
  have notClean : ¬ RowBand.Clean N P k M L := miss paths ss ok top
  refine ⟨N,P,hn,hp,paths,ss,ok,top,?_,fun good => notClean (weaken good tl),?_,?_⟩
  · apply lt_of_not_ge
    intro low
    exact notClean (weaken (regularization_list_output_average_of_linear_mass_with_factor
      (k:=k) true hn hp dense long low) tl)
  · rcases grid paths ss ok (hn.trans_le dense) top pt with g | g
    · exact (notClean (weaken g gl)).elim
    · exact g
  · intro lo hi
    rcases axis paths ss ok (hn.trans_le dense) top lo hi pt with h | h
    · exact (notClean (weaken h al)).elim
    · exact h

theorem indexed_iff :
    (∃ C, RowBand.Indexed k C) ↔ ∃ t : ℕ, 0 < t ∧ ¬ Failure k t := by
  constructor
  · rintro ⟨C,h⟩
    refine ⟨C+1,by omega,?_⟩
    rintro ⟨N,P,hn,hp,paths,ss,ok,top,_,miss,_⟩
    obtain ⟨rows,nd,legal,best,clean⟩ := h hn hp
    have eq : Comparison.mass rows = ∑ i, (paths i).length :=
      Nat.le_antisymm (top rows nd legal) (best paths ss ok)
    rw [eq] at clean
    exact miss (weaken clean (by omega))
  · rintro ⟨t,pt,good⟩
    by_contra bad
    exact good (failure bad pt)

theorem literal_iff (lo : 6 ≤ k) (hi : k ≤ 8) :
    (∃ C, RowBand.Literal k C) ↔ ∃ t : ℕ, 0 < t ∧ ¬ Failure k t :=
  (RowBand.literal_iff_test lo hi).trans ((RowBand.indexed_iff_test lo hi).symm.trans indexed_iff)

end OnlineReachabilityPreservers.Profile
