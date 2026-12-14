import OnlineReachabilityPreservers.ShoreCleaning

/-! On failure, every large linear restriction must contain many
beginnings of runs. Such a run spans exponentially many blocks via
a two-step return, although its positions lie in a single block. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Shore
open Finset HalfCrossing Comparison RowBand
local notation "Before" => SourceAudit.BeforeIn
variable {n p W q : ℕ} {src rows : Family n p} {i : Fin p} {x : Fin n}

theorem Run.span {rev : Bool} (h : Run (Shift src W i rev) q x) :
    ∃ y, block src W i x = block src W i y ∧
      if rev then (right src W i y).val + 2*q ≤ (right src W i x).val
      else (left src W i x).val + 2*q ≤ (left src W i y).val := by
  induction q generalizing x with
  | zero => exact ⟨x,rfl,by simp⟩
  | succ q ih =>
    obtain ⟨y,⟨_,same,_,_,jump⟩,tail⟩ := h
    obtain ⟨z,eq,bound⟩ := ih tail
    refine ⟨z,same.trans eq,?_⟩
    cases rev <;> simp only [Bool.false_eq_true,ite_false,ite_true] at * <;> omega

theorem power (ss : ∀ i, (src i).Nodup) (hq : 0 < q) (no : ¬ Short src W q i x) :
    4^q ≤ n/W := by
  have large (P : ℕ → Prop) (bound : ∀ d, P d → d ≤ n/W)
      (high : 2*q ≤ (index n P).val) : 4^q ≤ n/W := by
    have bd := index_bounds (n:=n) P fun d h => (bound d h).trans (Nat.div_le_self ..)
    rcases bd.1 with zero | ok
    · rw [zero,Fin.val_zero] at high
      omega
    exact (show 4^q = 2^(2*q) by rw [pow_mul]; rfl).trans_le
      ((Nat.pow_le_pow_right (by decide : 0 < 2) high).trans (bound _ ok))
  have cap {y z d} (e : Reach src W i y z d) : d ≤ n/W := by
    have size : (src i).length ≤ n := by
      rw [← List.toFinset_card_of_nodup (ss i)]
      simpa using card_le_univ (src i).toFinset
    exact (Nat.le_add_left _ _).trans (e.2.2.1.trans
      (Nat.div_le_div_right ((List.idxOf_le_length ..).trans size)))
  unfold Short at no
  rw [not_and_or,not_not,not_not] at no
  rcases no with h|h
  · obtain ⟨y,_,le⟩ := Run.span h
    change (left src W i x).val + 2*q ≤ (left src W i y).val at le
    exact large (fun d => ∃ z, Reach src W i y z d)
      (fun _ e => e.elim fun _ h => cap h) ((Nat.le_add_left ..).trans le)
  obtain ⟨y,_,le⟩ := Run.span h
  change (right src W i y).val + 2*q ≤ (right src W i x).val at le
  exact large (fun d => ∃ z, Reach src W i z x d)
    (fun _ e => e.elim fun _ h => cap h) ((Nat.le_add_left ..).trans le)

open scoped Classical in
noncomputable def many (src : Family n p) (W q : ℕ) : ℕ :=
  ∑ i, ((src i).toFinset.filter fun x => ¬ Short src W q i x).card

theorem obstruction (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 6)
    (hn : 0 < n) (hp : 0 < p) (hq : 0 < q) (pos : 0 < mass rows)
    (fail : ¬ Clean n p 6 (mass rows) (price q 4)) :
    let M := mass rows
    let W := M/p
    4^q ≤ n/W ∧ ∃ src : Family n p, (∀ i, (src i).Sublist (rows i)) ∧ Unique src ∧
      M ≤ 2*mass src ∧ M < 4*many src W q := by
  classical
  intro M W
  obtain ⟨src,sub,one,_,_,share⟩ := prune_ordered_indices ss (by decide : 3 ≤ 6) free
  have nd i := (sub i).nodup (ss i)
  have half : M ≤ 2*mass src := by unfold M mass; exact_mod_cast share
  have low : 4 * count src W q < M := (necessary ss free hn hp hq pos fail).2 src sub one
  have eq : count src W q + many src W q = mass src := by
    unfold count many mass
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ =>
      (card_filter_add_card_filter_not ..).trans (List.toFinset_card_of_nodup (nd i))
  refine ⟨?_,src,sub,one,half,by omega⟩
  have high : 0 < many src W q := by omega
  by_contra bad
  apply high.ne'
  unfold many
  apply sum_eq_zero
  intro i _
  apply card_eq_zero.mpr
  exact eq_empty_of_forall_notMem fun x h => bad (power nd hq (mem_filter.mp h).2)

end OnlineReachabilityPreservers.Shore
