import OnlineReachabilityPreservers.HalfCrossingArrival
import OnlineReachabilityPreservers.DetourHalfOutput

/-! Reserve an alternative entrance at every surviving row incidence. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.TerminalCut
open Detour Finset
local notation "Before" => SourceAudit.BeforeIn
variable {p t : ℕ} {V : Type} [LinearOrder V] {rows kept : Fin p → List V}

/-- The chain first reaches v on i. Its preceding rows, together with
the river R, will be set aside when this entrance is chosen. -/
def Entrance (rows : Fin p → List V) (t : ℕ) (v : V) (i R : Fin p)
    (a : List (Fin p)) : Prop :=
  a.length ≤ t ∧ (i :: R :: a).Nodup ∧ ∃ x u,
    Before rows R x v ∧ Guarded rows (fun _ y => y ≠ v) x u a ∧ Before rows i u v

def Possible (rows : Fin p → List V) (t : ℕ) (v : V) (i R : Fin p) :=
  ∃ a, Entrance rows t v i R a

def Reserved (rows kept : Fin p → List V) (t : ℕ) : Prop :=
  ∀ ⦃i v R⦄, v ∈ kept i → Possible rows t v i R →
    ∃ S a, R ≤ S ∧ Entrance rows t v i S a ∧ ∀ j ∈ S :: a, kept j = []

theorem reserve [Fintype V] (rows : Fin p → List V) (ss : ∀ i, (rows i).Nodup) (t : ℕ) :
    ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      (∑ i, (rows i).length) ≤ 4*(t+1)*∑ i, (kept i).length ∧ Reserved rows kept t := by
  classical
  have pick (i : Fin p) (v : V) : ∃ b : List (Fin p), i ∉ b ∧ b.length ≤ t+1 ∧
      ∀ R, Possible rows t v i R → ∃ S a, R ≤ S ∧ Entrance rows t v i S a ∧ b = S :: a := by
    let options := univ.filter (Possible rows t v i)
    by_cases ne : options.Nonempty
    · let S := options.max' ne
      obtain ⟨a,ok⟩ := (mem_filter.mp (show S ∈ options from max'_mem options ne)).2
      exact ⟨S :: a,(List.nodup_cons.mp ok.2.1).1,by simpa using ok.1,
        fun R good => ⟨S,a,le_max' options R (mem_filter.mpr ⟨mem_univ _,good⟩),ok,rfl⟩⟩
    exact ⟨[],by simp,by simp,fun R good =>
      (ne ⟨R,mem_filter.mpr ⟨mem_univ _,good⟩⟩).elim⟩
  choose bad off size bound using pick
  obtain ⟨kept,sub,mass,apart⟩ := cut_incidence Prod.fst ss (Nat.succ_pos t)
    (fun a => (bad a.1 a.2).toFinset)
    (fun a hit => off a.1 a.2 (List.mem_toFinset.mp hit))
    (fun a => (List.toFinset_card_le _).trans (size a.1 a.2))
  refine ⟨kept,sub,mass,?_⟩
  intro i v R hit good
  obtain ⟨S,a,le,ok,eq⟩ := bound i v R good
  refine ⟨S,a,le,ok,fun j hj => List.eq_nil_iff_forall_not_mem.mpr fun z hz =>
    apart i v hit j z hz (List.mem_toFinset.mpr ?_)⟩
  rw [eq]
  exact hj

end OnlineReachabilityPreservers.TerminalCut
