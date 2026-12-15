import OnlineReachabilityPreservers.ZoneIrisTrace

/-! Any four-step segment with endpoints on an unused path has distinct labels. Extract the exact list for splicing. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.EightRanks
open Finset Detour
open SevenRanks (Base Test Last score score_ge Saved apart)
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows kept : Fin p → List (Fin n)}
  {P A B C D E R S : Fin p} {x y z u v w t : Fin n}

namespace Trace
variable (c : Trace rows kept)

def Used (c : Trace rows kept) (s t : ℕ) (l : List (Fin p)) :=
  ∀ i ∈ l, ∃ j, s ≤ j ∧ j < t ∧ c.r j = i

theorem distinct {s t : ℕ} (endAt : t ≤ c.l) (len : t ≤ s+4)
    (on : c.v s ∈ rows P) (last : c.v t ∈ rows P)
    (off : ∀ j, s ≤ j → j < t → c.r j ≠ P) {i j : ℕ}
    (lo : s ≤ i) (lt : i < j) (hi : j < t) : c.r i ≠ c.r j := by
  rcases (show j = i+1 ∨ j = i+2 ∨ (i = s ∧ j = s+3 ∧ t = s+4) by omega)
    with rfl|rfl|⟨rfl,rfl,rfl⟩
  · exact c.adj _ (by omega)
  · exact c.skip _ (by omega)
  intro eq
  exact c.notOn (off _ le_rfl (by omega)) (c.localRise _ endAt eq) on last

theorem segment {G : Fin p → Fin n → Prop} {s t : ℕ} (start : s ≤ t) (endAt : t ≤ c.l)
    (nd : ∀ ⦃i j⦄, s ≤ i → i < j → j < t → c.r i ≠ c.r j)
    (ok : ∀ j, s ≤ j → j < t → G (c.r j) (c.v (j+1))) :
    ∃ l, Guarded rows G (c.v s) (c.v t) l ∧ Route kept (c.v s) (c.v t) l ∧
      l.Nodup ∧ l.length = t-s ∧ c.Used s t l := by
  rcases start.eq_or_lt with rfl|lt
  · exact ⟨[],.nil _,.nil _,by simp,by simp,by simp [Used]⟩
  obtain ⟨l,a,b,one,len,used⟩ := segment (G:=G) (s:=s+1) lt endAt
    (fun _ _ lower => nd (by omega)) (fun j lower => ok j (by omega))
  refine ⟨c.r s::l,.cons ⟨c.old s (by omega),ok s le_rfl lt⟩ a,
    .cons (c.step s (by omega)) b,List.nodup_cons.mpr ⟨?_,one⟩,?_,?_⟩
  · intro hit
    obtain ⟨j,lo,hi,e⟩ := used _ hit
    exact nd le_rfl lo hi e.symm
  · rw [List.length_cons];omega
  intro i hit
  rcases List.mem_cons.mp hit with rfl | m
  · exact ⟨s,le_rfl,lt,rfl⟩
  obtain ⟨j,lo,hi,e⟩ := used _ m
  exact ⟨j,by omega,hi,e⟩
termination_by t-s
decreasing_by omega

theorem avoid {s t : ℕ} {l : List (Fin p)} (u : c.Used s t l)
    (off : ∀ j, s ≤ j → j < t → c.r j ≠ P) : P ∉ l := by
  intro m
  obtain ⟨j,lo,hi,e⟩ := u P m
  exact off j lo hi e

theorem terminal {i : ℕ} (hi : i < c.l) : Last c.R (c.v c.l) (c.r i) (c.v (i+1)) :=
  fun e => c.last i (c.inj hi le_rfl e)

end Trace

end OnlineReachabilityPreservers.EightRanks
