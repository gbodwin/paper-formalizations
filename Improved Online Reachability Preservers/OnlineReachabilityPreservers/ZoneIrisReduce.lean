import OnlineReachabilityPreservers.ZoneIrisRepeat

/-! Jump to the last occurrence of each projected path. The resulting route is a forbidden half bridge. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.EightRanks
open Finset Detour
open SevenRanks (Last)
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows kept : Fin p → List (Fin n)}
  {P A B C D E R S : Fin p} {x y z u v w t : Fin n}

namespace Trace
variable (c : Trace rows kept)

theorem reduce (i : ℕ) (le : i ≤ c.l) :
    ∃ u, Guarded rows (Last c.R (c.v c.l)) (c.v i) (c.v c.l) u ∧ u.Nodup ∧
      u.length ≤ c.l-i ∧ ∀ P ∈ u, ∃ j, i ≤ j ∧ j < c.l ∧ c.r j = P := by
  rcases le.eq_or_lt with rfl|lt
  · exact ⟨[],.nil _,by simp,by simp,by simp⟩
  let s := (Ico i c.l).filter fun j => c.r j = c.r i
  have hit : s.Nonempty := ⟨i,mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl,lt⟩,rfl⟩⟩
  let j := s.max' hit
  obtain ⟨hj,eq⟩ := mem_filter.mp (show j ∈ s from max'_mem s hit)
  obtain ⟨lo,hi⟩ := mem_Ico.mp hj
  have guard : Last c.R (c.v c.l) (c.r j) (c.v (j+1)) :=
    fun e => c.last _ (c.inj hi le_rfl e)
  obtain ⟨u,tail,nd,len,used⟩ := reduce (j+1) hi
  refine ⟨c.r j::u,.cons ⟨c.shortcut lo hi eq.symm,guard⟩ tail,
    List.nodup_cons.mpr ⟨?_,nd⟩,by rw [List.length_cons]; omega,?_⟩
  · intro present
    obtain ⟨z,low,up,same⟩ := used _ present
    have : z ≤ j := le_max' s z (mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,up⟩,same.trans eq⟩)
    omega
  intro P mem
  rcases List.mem_cons.mp mem with rfl|rest
  · exact ⟨j,lo,hi,rfl⟩
  obtain ⟨z,low,up,same⟩ := used _ rest
  exact ⟨z,by omega,up,same⟩
termination_by c.l-i
decreasing_by simp only [j,s] at *; omega

include c in
theorem impossible : False := by
  obtain ⟨u,r,nd,len,used⟩ := c.reduce 0 (Nat.zero_le _)
  refine c.ban c.river r nd ?_ (len.trans ((Nat.sub_le ..).trans c.short))
  intro hit
  obtain ⟨j,_,hi,eq⟩ := used _ hit
  exact c.outside j hi eq

end Trace

end OnlineReachabilityPreservers.EightRanks
