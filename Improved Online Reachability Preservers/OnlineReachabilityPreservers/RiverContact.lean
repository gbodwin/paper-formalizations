import OnlineReachabilityPreservers.RiverSplit

/-! Under triangle exclusion and unique intersections, a failed river
bypass must start on the repeated row at the terminal itself. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.River
open ForcedTurn
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [DecidableEq V] {rows : I → List V} {P R : I} {s t : V}

def LinearMeet (rows : I → List V) : Prop :=
  ∀ ⦃i j x y⦄, i ≠ j → x ∈ rows i → x ∈ rows j → y ∈ rows i → y ∈ rows j → x = y

theorem one_off (meet : LinearMeet rows) {i : I} {x y : V} (hx : x ∈ rows P)
    (hy : y ∈ rows P) (edge : Before rows i x y) (ne : i ≠ P) : False :=
  listBefore_ne edge (meet ne edge.1 hx edge.2.1 hy)

theorem two_off (meet : LinearMeet rows) (safe : NoDirectedComparisonTriangle rows)
    (free : BridgeFree (Before rows) 7) {i j : I} {x y z : V}
    (hx : x ∈ rows P) (hz : z ∈ rows P)
    (first : Before rows i x y) (last : Before rows j y z) (ip : i ≠ P) (jp : j ≠ P) : False := by
  rcases lt_trichotomy ((rows P).idxOf x) ((rows P).idxOf z) with lt|eq|gt
  · obtain ⟨l,le,⟨w⟩⟩ := finishStep ip.symm first jp.symm (.inr last)
    exact (safe.noWalkSeven (@meet) free (by omega) (show Before rows P x z from ⟨hx,hz,lt⟩)).false w
  · have same := (List.idxOf_inj hx).mp eq
    subst z
    by_cases ij : i = j
    · subst j
      exact first.2.2.not_ge last.2.2.le
    exact listBefore_ne first (meet ij first.1 last.2.1 first.2.1 last.1)
  exact safe first last (show Before rows P z x from ⟨hz,hx,gt⟩)

theorem terminal_contact (meet : LinearMeet rows) (safe : NoDirectedComparisonTriangle rows)
    (free : BridgeFree (Before rows) 7)
    (w : OtherRowWalk rows R s t 7) (minimal : ∀ {l}, OtherRowWalk rows R s t l → 7 ≤ l)
    {a : ℕ} (ha : a ≤ 2) (eq : w.row a = w.row (a+4)) {z : V} {B C D : I}
    (ret : EightReturn rows R t z B C D) (zs : Before rows R z s) :
    a = 2 ∧ B = w.row a := by
  let P := w.row a
  have off (j : ℕ) (hj : j < 7) (out : j < a ∨ a+4 < j) : w.row j ≠ P := by
    intro e
    rcases out with lt|lt
    · have := triangle_free_repeat_gap (@meet) safe w (fun p => minimal p) lt (by omega) e
      omega
    have := triangle_free_repeat_gap (@meet) safe w (fun p => minimal p) lt hj (eq.symm.trans e.symm)
    omega
  have before : w.vertex a ∈ rows P := (w.step a (by omega)).2.1
  have after : w.vertex (a+5) ∈ rows P := by
    unfold P
    rw [eq]
    exact (w.step (a+4) (by omega)).2.2.1
  have rp : R ≠ P := (w.step a (by omega)).1.symm
  have saved := ret
  obtain ⟨_,_,_,_,u,v,tu,uv,vz⟩ := ret
  have tx := tu.1
  rw [← w.last] at tx
  have eqB : B = P := by
    by_contra bad
    have left (e : a ≤ 1) : D ≠ P := by
      intro d
      have h := vz.2.1
      rw [d] at h
      interval_cases a
      · rw [w.first] at before
        exact one_off meet h before zs rp
      · have next := (w.step 0 (by decide)).2
        rw [w.first] at next
        exact two_off meet safe free h before zs next rp (off 0 (by decide) (by omega))
    have c : C ≠ P := by
      intro c
      have cu := uv.1
      have cv := uv.2.1
      rw [c] at cu cv
      interval_cases a
      · rw [w.first] at before
        exact two_off meet safe free cv before vz zs (left (by decide)) rp
      · have last := (w.step 6 (by decide)).2
        change Before rows (w.row 6) (w.vertex 6) (w.vertex 7) at last
        rw [w.last] at last
        exact two_off meet safe free after cu last tu (off 6 (by decide) (by omega)) bad
      · change w.vertex 7 ∈ rows P at after
        rw [w.last] at after
        exact one_off meet after cu tu bad
    have d : D ≠ P := by
      by_cases e : a ≤ 1
      · exact left e
      have step := vz.1
      intro d
      rw [d] at step
      rw [show a+5 = 7 by omega,w.last] at after
      exact two_off meet safe free after step tu uv bad c
    exact no_bypass (@meet) safe free w (fun v => minimal v) ha eq
      saved bad c d zs
  refine ⟨?_,eqB⟩
  rw [eqB] at tx
  interval_cases a
  · exact (two_off meet safe free after tx (w.step 5 (by decide)).2 (w.step 6 (by decide)).2
      (off 5 (by decide) (by omega)) (off 6 (by decide) (by omega))).elim
  · exact (one_off meet after tx (w.step 6 (by decide)).2 (off 6 (by decide) (by omega))).elim
  · rfl

end OnlineReachabilityPreservers.River
