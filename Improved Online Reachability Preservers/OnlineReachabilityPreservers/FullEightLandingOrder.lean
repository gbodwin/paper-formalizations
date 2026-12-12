import OnlineReachabilityPreservers.FullEightLanding

/-! One scalar per retained incidence controls every dangerous repeated parent. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
local notation "Before" => SourceAudit.BeforeIn
open Finset
variable {I V : Type*} [DecidableEq V]

/-- With no directed triangles, a repeat has at least three intervening steps. -/
theorem triangle_free_repeat_gap {rows : I → List V}
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ rows i → x ∈ rows j →
      y ∈ rows i → y ∈ rows j → x = y)
    (safe : NoDirectedComparisonTriangle rows) {R s t l}
    (w : OtherRowWalk rows R s t l)
    (short : ∀ {q}, OtherRowWalk rows R s t q → l ≤ q)
    {a b : ℕ} (lt : a < b) (inside : b < l) (eq : w.row a = w.row b) : a+4 ≤ b := by
  have gap := shortest_otherRowWalk_repeat_gap w (fun u => short u) (@unique) lt inside eq
  by_contra! small
  have pos : b = a+3 := by omega
  subst b
  have back := (shortest_otherRowWalk w (fun u => short u)).2 _ _ lt inside eq
  have first := (w.step a (by omega)).2
  rw [eq] at first
  have last := (w.step (a+3) inside).2
  have close : Before rows (w.row (a+3)) (w.vertex (a+3)) (w.vertex (a+1)) :=
    ⟨last.1,first.2.1,last.2.2.trans (back.2.2.trans first.2.2)⟩
  exact safe close (w.step (a+1) (by omega)).2 (w.step (a+2) (by omega)).2

/-- On a repeat at steps a and a+4, the two scores of the first step
enclose the entire second step in reverse order. -/
def EightRanked (rows : I → List V) (f : I → V → ℕ) : Prop :=
  (∀ P x, x ∈ rows P → f P x ≤ (rows P).idxOf x) ∧
  ∀ ⦃R s t⦄, Before rows R s t → ∀ (w : OtherRowWalk rows R s t 7) (a : ℕ),
    a ≤ 2 → w.row a = w.row (a+4) →
    f (w.row a) (w.vertex (a+1)) ≤ (rows (w.row a)).idxOf (w.vertex (a+4)) ∧
    (rows (w.row a)).idxOf (w.vertex (a+5)) ≤ f (w.row a) (w.vertex a)

/-- The score works simultaneously for all competing walks of length seven.
Distinct rows are assumed to intersect in at most one vertex. -/
theorem exists_eight_ranked [Fintype I] [Fintype V] (rows : I → List V)
    (ss : ∀ i, (rows i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ rows i → x ∈ rows j →
      y ∈ rows i → y ∈ rows j → x = y)
    (free : BridgeFree (Before rows) 7) (safe : NoDirectedComparisonTriangle rows) :
    ∃ kept : I → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      (∑ i, (rows i).length) ≤ 625 * ∑ i, (kept i).length ∧
      ∃ f, EightRanked kept f := by
  obtain ⟨land,B,C,D,spec⟩ := exists_eight_landing rows
  obtain ⟨core,part,first,cut⟩ := seven_two_cuts rows ss B C
  obtain ⟨kept,second,last,third⟩ := seven_two_cuts core (fun i => (part i).nodup (ss i)) D D
  have sub (i) := (second i).trans (part i)
  have mass := first.trans ((Nat.mul_le_mul_left 25 last).trans_eq
    (show 25*(25*∑ i, (kept i).length) = 625*∑ i, (kept i).length by rw [← mul_assoc]; rfl))
  let f (P : I) (x : V) := landingRank (rows P) (kept P) (land P x)
  refine ⟨kept,sub,mass,f,?_,?_⟩
  · intro P x hx
    exact landingRank_le (ss P) (sub P) hx (spec P x ((sub P).subset hx)).2.2.1
  intro R s t st w a ha eq
  have lift {i x y} (h : Before kept i x y) : Before rows i x y :=
    listBefore_of_sublist (ss i) (sub i) h
  let old : OtherRowWalk rows R s t 7 :=
    ⟨w.vertex,w.row,w.first,w.last,fun q h => ⟨(w.step q h).1,lift (w.step q h).2⟩⟩
  have minimal {l : ℕ} (walk : OtherRowWalk rows R s t l) : 7 ≤ l := by
    by_contra! bad
    exact (safe.noWalkSeven (@unique) free (by omega) (lift st)).false walk
  let P := w.row a
  let u := w.vertex a
  let x := w.vertex (a+1)
  let y := w.vertex (a+4)
  let v := w.vertex (a+5)
  have ux : Before kept P u x := (w.step a (by omega)).2
  have yv : Before kept P y v := by
    unfold P; rw [eq]; exact (w.step (a+4) (by omega)).2
  have away (j : ℕ) (lo : a < j) (hi : j < a+4) : P ≠ w.row j := by
    intro same
    have := triangle_free_repeat_gap (@unique) safe old (fun h => minimal h)
      lo (by omega) same
    omega
  constructor
  · have ret : EightReturn rows P x y (w.row (a+1)) (w.row (a+2)) (w.row (a+3)) :=
      ⟨(lift yv).1,away _ (by omega) (by omega),away _ (by omega) (by omega),
        away _ (by omega) (by omega),w.vertex (a+2),w.vertex (a+3),
        (old.step (a+1) (by omega)).2,(old.step (a+2) (by omega)).2,(old.step (a+3) (by omega)).2⟩
    exact landingRank_le (ss P) (sub P) yv.1
      ((spec P x (lift ux).2.1).2.2.2 y _ _ _ ret)
  apply le_landingRank yv.2.1
  obtain ⟨hit,dummy|ret,_⟩ := spec P u (lift ux).1
  · have back : Before rows P v u := by
      have b := (shortest_otherRowWalk old (fun h => minimal h)).2 a (a+4)
        (by omega) (by omega) eq
      change Before rows (w.row (a+4)) v u at b
      rwa [← eq] at b
    change (rows P).idxOf v ≤ (rows P).idxOf (land P u)
    rw [dummy]
    exact back.2.2.le
  · apply le_of_not_gt
    intro lt
    have endStep : Before rows P (land P u) v := ⟨hit,(lift yv).2.1,lt⟩
    have separate := cut P u R s ((second P).subset ux.1) ((second R).subset st.1)
    have off := third P u R s ux.1 st.1
    obtain ⟨short⟩ := old.replace_five ha ret (separate.1 ret.2.1)
      (separate.2 ret.2.2.1) (off.1 ret.2.2.2.1) endStep
    exact (by decide : ¬ 7 ≤ 6) (minimal short)


/-- No step on one piece spans another piece's step in the score order. -/
def LandingSeparated {J : Type*} (row : List V) (pieces : J → List V) (f : V → ℕ) : Prop :=
  ∀ ⦃i j : J⦄ ⦃u x y v⦄, i ≠ j → Before pieces i u x → Before pieces j y v →
    f x ≤ row.idxOf y → row.idxOf v ≤ f u → False

end OnlineReachabilityPreservers
