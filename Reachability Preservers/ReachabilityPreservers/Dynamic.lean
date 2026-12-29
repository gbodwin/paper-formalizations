import ReachabilityPreservers.Sampling
namespace ReachabilityPreservers
open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] {G H : Graph V} {S : Finset V}

/-- Active source-arc incidences. A deletion either removes the arc itself or
causes its tail to lose reachability. -/
noncomputable def active (G : Graph V) (S : Finset V) :=
  (S ×ˢ G).filter (fun z => Reach G z.1 z.2.1)

omit [DecidableEq V] in
theorem active_mono (sub : H ⊆ G) (S : Finset V) : active H S ⊆ active G S := by
  intro z h
  obtain ⟨m,r⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨product_subset_product (by rfl) sub m,liftReach sub r⟩

theorem lost {s : V} {e : V × V}  :
    (s,e) ∈ active G S \ active H S ↔
    s ∈ S ∧ e ∈ G ∧ Reach G s e.1 ∧ (e ∉ H ∨ ¬Reach H s e.1) := by
  simp only [active,mem_sdiff,mem_filter,mem_product]
  grind

/-- Each source probes the removed arc, then incidence losses propagate. -/
noncomputable def scans (S : Finset V) : Cost V :=
  fun _ G e => S.card + (active G S \ active (G.erase e) S).card

theorem telescoping (G : Graph V) (S : Finset V) {j : ℕ} (u : Updates (scans S) G j) :
    j ≤ G.card*S.card + (active G S).card := by
  generalize ht : scans S = t at u
  induction u with
  | nil => omega
  | @cons t G e n he _ ih =>
    subst t
    have b := ih rfl
    have eq := card_sdiff_add_card_eq_card (active_mono (erase_subset e G) S)
    have c : (G.erase e).card + 1 = G.card := card_erase_add_one he
    have h := congrArg (fun v => v*S.card) c
    simp only [add_mul,one_mul] at h
    unfold scans
    omega

theorem scan_bound (G : Graph V) (S : Finset V) {j : ℕ} (u : Updates (scans S) G j) :
    j ≤ 2*G.card*S.card := by
  have a : (active G S).card ≤ S.card*G.card :=
    card_filter_le _ _ |>.trans (card_product _ _).le
  nlinarith [telescoping G S u]

/-- A decrement-only cascade repeatedly removes unsupported reachable labels. -/
def Supported (H : Graph V) (s : V) (T : Finset V) (v : V) : Prop :=
  v = s ∨ ∃ u ∈ T, (u,v) ∈ H

def Ranked (H : Graph V) (rank : V → ℕ) := ∀ e ∈ H, rank e.1 < rank e.2

inductive Cascade (H : Graph V) (s : V) : Finset V → Finset V → Prop
  | stop {T} (stable : ∀ v ∈ T, Supported H s T v) : Cascade H s T T
  | drop {T U v} (present : v ∈ T) (dead : ¬Supported H s T v)
      (next : Cascade H s (T.erase v) U) : Cascade H s T U

theorem cascade_exists (H : Graph V) (s : V) (T : Finset V) :
    ∃ U, Cascade H s T U := by
  by_cases h : ∀ v ∈ T, Supported H s T v
  · exact ⟨T,.stop h⟩
  push Not at h
  obtain ⟨v,hv,d⟩ := h
  obtain ⟨U,r⟩ := cascade_exists H s (T.erase v)
  exact ⟨U,.drop hv d r⟩
termination_by T.card
decreasing_by exact card_erase_lt_of_mem hv

omit [DecidableEq V] in
theorem stable_reach {s : V} {T : Finset V} {rank : V → ℕ}
    (dag : Ranked H rank) (stable : ∀ v ∈ T, Supported H s T v)
    (v : V) (hv : v ∈ T) : Reach H s v := by
  rcases stable v hv with rfl|⟨u,hu,e⟩
  · exact .refl
  exact (stable_reach dag stable u hu).tail e
termination_by rank v
decreasing_by exact dag _ e

theorem cascade_exact {s : V} {T U : Finset V} {rank : V → ℕ}
    (dag : Ranked H rank) (sub : H ⊆ G)
    (start : ∀ v, v ∈ T ↔ Reach G s v) (c : Cascade H s T U) :
    ∀ v, v ∈ U ↔ Reach H s v := by
  have keep : ∀ v, Reach H s v → v ∈ T := fun v h => (start v).mpr (liftReach sub h)
  clear start
  induction c with
  | stop a => exact fun v => ⟨stable_reach dag a v,keep v⟩
  | @drop T U v hv d _ ih =>
    apply ih
    intro w hw
    refine mem_erase.mpr ⟨?_,keep w hw⟩
    intro e
    subst w
    apply d
    rcases hw.cases_tail with eq|⟨x,r,hx⟩
    · exact .inl eq
    exact .inr ⟨x,keep x r,hx⟩

end ReachabilityPreservers
