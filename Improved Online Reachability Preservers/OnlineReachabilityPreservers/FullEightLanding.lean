import OnlineReachabilityPreservers.FullSevenConstant
import OnlineReachabilityPreservers.HalfSixTerminalScore

/-! Order constraints at a parent repeated in a shortest seven-step walk. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
local notation "Before" => SourceAudit.BeforeIn
open Finset
variable {I V : Type*} [DecidableEq V] {rows : I → List V}

/-- Return to P from x in three comparisons off P. -/
def EightReturn (rows : I → List V) (P : I) (x y : V) (B C D : I) : Prop :=
  y ∈ rows P ∧ P ≠ B ∧ P ≠ C ∧ P ≠ D ∧
    ∃ z v, Before rows B x z ∧ Before rows C z v ∧ Before rows D v y

/-- Pick the earliest reachable landing on the row, allowing the starting
point itself. The three chosen row labels will be used in the cut. -/
theorem exists_eight_landing (rows : I → List V) :
    ∃ (land : I → V → V) (first mid last : I → V → I), ∀ P x, x ∈ rows P →
      land P x ∈ rows P ∧
      (land P x = x ∨ EightReturn rows P x (land P x) (first P x) (mid P x) (last P x)) ∧
      (rows P).idxOf (land P x) ≤ (rows P).idxOf x ∧
      ∀ y B C D, EightReturn rows P x y B C D →
        (rows P).idxOf (land P x) ≤ (rows P).idxOf y := by
  classical
  suffices h : ∀ P x, ∃ y B C D, x ∈ rows P →
      y ∈ rows P ∧ (y = x ∨ EightReturn rows P x y B C D) ∧
      (rows P).idxOf y ≤ (rows P).idxOf x ∧
      ∀ v a b c, EightReturn rows P x v a b c → (rows P).idxOf y ≤ (rows P).idxOf v by
    choose y B C D spec using h
    exact ⟨y,B,C,D,spec⟩
  intro P x
  by_cases on : x ∈ rows P
  · let T := (rows P).toFinset.filter fun y => y = x ∨ ∃ B C D, EightReturn rows P x y B C D
    have start : x ∈ T := mem_filter.mpr ⟨List.mem_toFinset.mpr on,.inl rfl⟩
    obtain ⟨y,hy,least⟩ := exists_min_image T (rows P).idxOf ⟨_,start⟩
    obtain ⟨hit,case⟩ := mem_filter.mp hy
    have best (v a b c) (h : EightReturn rows P x v a b c) :=
      least v (mem_filter.mpr ⟨List.mem_toFinset.mpr h.1,.inr ⟨a,b,c,h⟩⟩)
    rcases case with eq | ⟨B,C,D,ret⟩
    · exact ⟨y,P,P,P,fun _ => ⟨List.mem_toFinset.mp hit,.inl eq,least x start,best⟩⟩
    exact ⟨y,B,C,D,fun _ => ⟨List.mem_toFinset.mp hit,.inr ret,least x start,best⟩⟩
  exact ⟨x,P,P,P,fun h => (on h).elim⟩

variable {R : I} {s t : V} {a : ℕ}

/-- Replace five steps of a competing walk by three returning steps
and one final step on the repeated parent. -/
theorem OtherRowWalk.replace_five (w : OtherRowWalk rows R s t 7) (ha : a ≤ 2)
    {B C D : I} {y : V}
    (ret : EightReturn rows (w.row a) (w.vertex a) y B C D)
    (br : B ≠ R) (cr : C ≠ R) (dr : D ≠ R)
    (close : Before rows (w.row a) y (w.vertex (a+5))) :
    Nonempty (OtherRowWalk rows R s t 6) := by
  obtain ⟨z,b,one,two,three⟩ := ret.2.2.2.2
  let v (q : ℕ) := if q ≤ a then w.vertex q else if q = a+1 then z else
    if q = a+2 then b else if q = a+3 then y else w.vertex (q+1)
  let r (q : ℕ) := if q < a then w.row q else if q = a then B else
    if q = a+1 then C else if q = a+2 then D else if q = a+3 then w.row a else w.row (q+1)
  have last : v 6 = t := by
    simp only [v,ite_eq_right (show ¬ 6 ≤ a by omega),ite_eq_right (show 6 ≠ a+1 by omega),
      ite_eq_right (show 6 ≠ a+2 by omega),ite_eq_right (show 6 ≠ a+3 by omega)]
    exact w.last
  refine ⟨⟨v,r,by simp [v,w.first],last,?_⟩⟩
  intro q hq
  rcases lt_trichotomy q a with lt|eq|gt
  · simpa only [r,v,ite_eq_left lt,ite_eq_left lt.le,ite_eq_left (show q+1 ≤ a by omega)] using w.step q (by omega)
  · subst q
    simpa [r,v] using (show B ≠ R ∧ Before rows B (w.vertex a) z from ⟨br,one⟩)
  by_cases eq : q = a+1
  · subst q
    simpa [r,v] using (show C ≠ R ∧ Before rows C z b from ⟨cr,two⟩)
  by_cases eq' : q = a+2
  · subst q
    simpa [r,v] using (show D ≠ R ∧ Before rows D b y from ⟨dr,three⟩)
  by_cases third : q = a+3
  · subst q
    simpa [r,v] using (show w.row a ≠ R ∧ Before rows (w.row a) y (w.vertex (a+5)) from
      ⟨(w.step a (by omega)).1,close⟩)
  simp only [r,v,ite_eq_right (show ¬ q < a by omega),ite_eq_right gt.ne',ite_eq_right eq,
    ite_eq_right eq',ite_eq_right third,ite_eq_right (show ¬ q ≤ a by omega),
    ite_eq_right (show ¬ q+1 ≤ a by omega),ite_eq_right (show q+1 ≠ a+1 by omega),
    ite_eq_right (show q+1 ≠ a+2 by omega),ite_eq_right (show q+1 ≠ a+3 by omega)]
  exact w.step (q+1) (by omega)

/-- The coordinate expressed in the surviving order, rounding down
when the selected landing was removed. -/
noncomputable def landingRank (row kept : List V) (y : V) :=
  (kept.toFinset.filter fun z => row.idxOf z ≤ row.idxOf y).sup kept.idxOf

theorem landingRank_le {row kept : List V} {y w : V} (simple : row.Nodup)
    (sub : kept.Sublist row) (on : w ∈ kept) (le : row.idxOf y ≤ row.idxOf w) :
    landingRank row kept y ≤ kept.idxOf w := by
  apply Finset.sup_le
  intro z hz
  obtain ⟨hit,bound⟩ := mem_filter.mp hz
  apply le_of_not_gt
  intro gt
  have rev : Before (fun _ : Unit => kept) () w z :=
    ⟨on,List.mem_toFinset.mp hit,gt⟩
  exact (listBefore_of_sublist (paths := fun _ : Unit => row) simple sub rev).2.2.not_ge
    (bound.trans le)

theorem le_landingRank {row kept : List V} {w y : V} (on : w ∈ kept)
    (le : row.idxOf w ≤ row.idxOf y) :
    kept.idxOf w ≤ landingRank row kept y :=
  le_sup (f := kept.idxOf) (mem_filter.mpr ⟨List.mem_toFinset.mpr on,le⟩)

end OnlineReachabilityPreservers
