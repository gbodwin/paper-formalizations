import PublicGoods.CoalitionLP
set_option autoImplicit false
namespace PublicGoods.Exact
variable {n k : ℕ}

structure Report (n : ℕ) where
  finding : Option (Witness n)
  calls : ℕ
  volume : ℕ

def scan (D : Data n k) (a : QV n) : List (List (Fin n)) → Report n
  | [] => ⟨none,0,0⟩
  | ids::rest =>
    let u := gain D a ids
    if 0 < u.value then ⟨some (certificate ids u),1,u.volume⟩
    else
      let r := scan D a rest
      ⟨r.finding,1+r.calls,u.volume+r.volume⟩

def teams (n : ℕ) := (List.finRange n).sublists.filter (fun ids => decide (ids ≠ []))

def classify (D : Data n k) (a : QV n) := scan D a (teams n)

/-- Invalid input is distinct from core membership. -/
def run (D : Data n k) (a : QV n) : Option (Report n) :=
  if feasibleQ a ∧ Valid D then some (classify D a) else none

theorem run_ok (D : Data n k) (a : QV n) (r : Report n) :
    run D a = some r ↔ feasibleQ a ∧ Valid D ∧ classify D a = r := by
  simp [run, and_assoc]

theorem team_props {ids : List (Fin n)} (h : ids ∈ teams n) :
    ids ≠ [] ∧ ids.length ≤ n := by
  obtain ⟨hs,hn⟩ := List.mem_filter.mp h
  exact ⟨of_decide_eq_true hn,by simpa using (List.mem_sublists.mp hs).length_le⟩

theorem teams_cover {C : Set (Fin n)} (hc : C.Nonempty) :
    ∃ ids ∈ teams n, team ids = C := by
  classical
  let ids := (List.finRange n).filter (fun i => decide (i ∈ C))
  have e : team ids = C := by ext; simp [team,ids]
  refine ⟨ids,List.mem_filter.mpr ⟨List.mem_sublists.mpr List.filter_sublist,
    decide_eq_true ?_⟩,e⟩
  intro hn
  rw [← e,hn] at hc
  simp [team] at hc

theorem scan_none (D : Data n k) (a : QV n) (ls : List (List (Fin n))) :
    (scan D a ls).finding = none ↔ ∀ ids ∈ ls, ¬0 < (gain D a ids).value := by
  induction ls with
  | nil => simp [scan]
  | cons ids ls ih =>
    by_cases h : 0 < (gain D a ids).value <;> simp [scan,h,ih]
    exact fun _ => le_of_not_gt h

theorem scan_check (D : Data n k) (a : QV n) (ls : List (List (Fin n))) (w : Witness n)
    (hl : ∀ ids ∈ ls, ids ≠ []) (he : (scan D a ls).finding = some w) :
    check D a w := by
  induction ls with
  | nil => simp [scan] at he
  | cons ids ls ih =>
    by_cases h : 0 < (gain D a ids).value
    · simp [scan,h] at he
      rw [← he]
      exact check_gain _ _ _ (hl ids (by simp)) h
    exact ih (fun l hh => hl l (by simp [hh])) (by simpa [scan,h] using he)

theorem classify_some (D : Data n k) (a : QV n) (w : Witness n)
    (he : (classify D a).finding = some w) : check D a w :=
  scan_check D a (teams n) w (fun _ hi => (team_props hi).1) he

theorem classify_iff (D : Data n k) (h : Valid D) (a : QV n) :
    (classify D a).finding = none ↔ (economy D h).Core (liftQ a) := by
  rw [classify,scan_none]
  constructor
  · intro hv C x hb
    obtain ⟨ids,hi,rfl⟩ := teams_cover hb.1
    exact hv ids hi (block_gain D h a ids hb)
  intro hc ids hi hv
  exact hc _ _ (gain_block D h a ids (team_props hi).1 hv)

def cost (n k : ℕ) := budget (n*(k+1)) n

theorem gain_volume (D : Data n k) (a : QV n) (ids : List (Fin n)) (hi : ids.length ≤ n) :
    (gain D a ids).volume ≤ cost n k := by
  apply volume_bound _ hi
  rw [rows_length]
  exact Nat.mul_le_mul_right _ hi

theorem upper_volume (D : Data n k) (i : Fin n) : (upper D i).volume ≤ cost n k := by
  apply volume_bound _ (List.length_finRange.le)
  rw [rows_length]
  exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (Nat.zero_le i.val |>.trans_lt i.isLt))

theorem scan_bound (D : Data n k) (a : QV n) (ls : List (List (Fin n)))
    (hl : ∀ ids ∈ ls, ids.length ≤ n) :
    (scan D a ls).calls ≤ ls.length ∧
    (scan D a ls).volume ≤ (scan D a ls).calls * cost n k := by
  induction ls with
  | nil => simp [scan]
  | cons ids ls ih =>
    have hu := gain_volume D a ids (hl _ (by simp))
    obtain ⟨hc,hv⟩ := ih (fun l hh => hl l (by simp [hh]))
    by_cases h : 0 < (gain D a ids).value
    · simp [scan,h,hu]
    simp only [scan,h,ite_false,List.length_cons,add_mul,one_mul]
    exact ⟨by omega,Nat.add_le_add hu hv⟩

theorem classify_bound (D : Data n k) (a : QV n) :
    (classify D a).calls ≤ 2^n ∧
    (classify D a).volume ≤ (classify D a).calls * cost n k := by
  obtain ⟨hc,hv⟩ := scan_bound D a (teams n) (fun _ hi => (team_props hi).2)
  exact ⟨hc.trans (by unfold teams; simpa [List.length_sublists] using
    List.length_filter_le (fun ids : List (Fin n) => decide (ids ≠ [])) (List.finRange n).sublists),hv⟩

end PublicGoods.Exact
