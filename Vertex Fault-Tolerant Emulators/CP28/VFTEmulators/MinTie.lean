import VFTEmulators.MinTail
namespace VFTEmulators.Online.Min
open Finset Node Job
open scoped ENNReal
noncomputable section
variable {m d : ℕ} {r : Job m} {F : Finset (Node m)} {c : Tape m d}

def alternate (r : Job m) := if r = test then ({t} : Finset (Node m)) else prefer r
def altTrace (c : Tape m d) : Schedule.Trace (Job m) (Node m) := ⟨take c,alternate⟩

def altFirst (P F : Finset (Node m)) :=
  P.card ≤ F.card ∧ (P.card = F.card → P = F ∨ P = {a} ∨ (P = {t} ∧ F ≠ {a}))

theorem alt_priority (bad : demand c r F) : altFirst (alternate r) F := by
  by_cases e : r = test
  · subst r
    have h := test_req bad
    have pos : 1 ≤ F.card := card_pos.mpr (by rcases h with h|h <;> exact ⟨_,h⟩)
    have ne : F ≠ {a} := by intro eq; simp [eq] at h
    simp [alternate,altFirst,pos,ne]
  have ne : prefer r ≠ {b} := by
    cases r <;> simp [prefer] at e ⊢
    intro eq
    have h : (a : Node m) ∈ ({b} : Finset _) := eq ▸ (show a ∈ ({a,z} : Finset (Node m)) by simp)
    simp at h
  rw [alternate,ite_eq_right e]
  obtain ⟨le,q⟩ := first_forcing bad
  refine ⟨le,fun h => ?_⟩
  rcases q h with k|k|k
  · exact .inl k
  · exact .inr (.inl k)
  exact (ne k.1).elim

theorem alt_same (c : Tape m d) (r : Job m) :
    (plan m).emulator (altTrace c) c r = H c r := by
  rw [← same]
  unfold Schedule.emulator
  apply congrArg (fun S => priorEdges c r ∪ S)
  apply biUnion_congr
  · rfl
  intro j hj
  have lt := (((plan m).past_iff (trace c)).mp hj).2
  have ne : j ≠ test := by
    intro eq
    subst j
    cases r <;> simp [plan,time] at lt <;> omega
  have h : (plan m).offered (altTrace c) j = (plan m).offered (trace c) j := by
    funext p
    have e : (altTrace c).fault j = (trace c).fault j := by simp [altTrace,trace,alternate,ne]
    unfold Schedule.offered
    rw [e]
    rfl
  unfold Schedule.bonus
  rw [h]

theorem alt_far (c : Tape m d) : (5 : ℝ≥0∞) < cost (G m) (H c test) unitW {t} u v := by
  rw [show cost (G m) (H c test) unitW {t} u v = cost (G m) (H c test) unitW {t} v u from
    cost_swap _ _ (fun _ => 1) _ _ _]
  apply lt_of_lt_of_le (show (5 : ℝ≥0∞) < ⊤ by norm_num)
  apply le_dist
  intro val p
  cases p with
  | @cons _ y _ price _ e tail =>
    have free : y ∉ ({t} : Finset (Node m)) := tail.start
    rcases classify e.2 with mem|⟨_,j,_,eq⟩
    · obtain ⟨r,_,lt,eq⟩ := prior_iff.mp mem
      cases r <;> simp [time,ends] at eq lt free; grind
    simp at eq

theorem alt_valid (c : Tape m d) : (plan m).Legal (altTrace c) c 2 := by
  refine ⟨well m,fun r => ?_⟩
  rw [alt_same]
  refine ⟨fun tk => ?_,((legal c).2 r).2⟩
  change demand c r (alternate r)
  unfold alternate
  split
  · subst r
    exact ⟨by simp,by simp [ends],by simp [ends],by simpa [unitW,ends] using alt_far c⟩
  exact force_min r tk

set_option maxHeartbeats 1600000 in
theorem only_bridge {p : Node m × Node m} (h : p ∈ (plan m).psi (altTrace c) r) :
    r = bridge := by
  classical
  obtain ⟨_,_,free,free',_,_,⟨_,hx⟩,⟨_,hy⟩⟩ := mem_filter.mp h
  change p.1 ∉ alternate r at free
  change p.2 ∉ alternate r at free'
  change s((ends r).1,p.1) ∈ priorEdges c r at hx
  change s((ends r).2,p.2) ∈ priorEdges c r at hy
  by_cases e : r = brace ∨ r = test
  · obtain ⟨j,_,lt,eq⟩ := prior_iff.mp hy
    rcases e with rfl|rfl <;> cases j <;> simp [alternate,prefer,time,ends] at eq lt free' <;> grind
  obtain ⟨j,_,lt,eq⟩ := prior_iff.mp hx
  cases r <;> cases j <;> simp [time,ends,alternate,prefer] at free eq lt e ⊢ <;> grind

theorem zero_mass (c : Tape m d) (r : Job m) :
    (plan m).mass (altTrace c) r = 0 := by
  classical
  apply sum_eq_zero
  intro p hp
  have hr := only_bridge hp
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro j hj
  obtain ⟨mem,ok⟩ := mem_filter.mp hj
  have lt := (((plan m).past_iff (altTrace c)).mp mem).2
  rw [hr,only_bridge ok] at lt
  exact (lt_irrefl _ lt)

theorem alternate_success (c : Tape m d) :
    (plan m).Legal (altTrace c) c 2 ∧
    (∀ r, (plan m).run c 2 alternate (time r) = (priorEdges c r,H c r)) ∧
    (∀ r, take c r → ∀ F, demand c r F → altFirst (alternate r) F) ∧
    (∀ r, (plan m).mass (altTrace c) r = 0) := by
  refine ⟨alt_valid c,?_,fun _ _ _ bad => alt_priority bad,zero_mass c⟩
  intro r
  have h := (plan m).run_eq (altTrace c) c 2 (alt_valid c) (time r)
  exact h.trans (Prod.ext rfl (alt_same c r))

end
end VFTEmulators.Online.Min
