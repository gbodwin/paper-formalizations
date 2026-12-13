import OnlineReachabilityPreservers.CrossingChain

/-! A path meeting two ends of three-step chains gives an extra step
in a competing walk. The proof uses the joint reversal on the later chain. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Crossing.Chain

open Cascade Detour OnlineReachabilityPreservers.Span Finset
local notation "Before" => SourceAudit.BeforeIn

variable {n p k r : ℕ} {rows src : Fin p → List (Fin n)} {T : Fin p → Finset (Fin n)}
  {i j a b c d f : Fin p} {x y z t u v w : Fin n}
  (h : Core rows src k) (budget : 2*r+7 ≤ k)
  (s : Chain rows src T r i j a x y z t)
  (q : Chain rows src T r b c d x u v w)

include h s

theorem terminal_off_first : t ∉ rows i :=
  fun mem => h.miss s.ja s.m.step s.e.step s.ij (s.apart h) s.l.step.2.1 mem

theorem terminal_off_middle : t ∉ rows j :=
  fun mem => listBefore_ne s.e.step (h.one s.ja s.m.step.2.1 s.e.step.1 mem s.e.step.2.1)

/-- After departing on an unused path the chain cannot meet its middle
path again, in either orientation of the last comparison. -/
theorem fourth_off_middle (af : a ≠ f) (ft : t ∈ rows f) (fw : w ∈ rows f)
    (tw : t ≠ w) : w ∉ rows j := by
  intro hit
  have jf : j ≠ f := by rintro rfl; exact s.terminal_off_middle h ft
  rcases listBefore_total (paths := rows) ft fw tw with next | prev
  · exact h.miss af s.e.step next s.ja jf s.m.step.2.1 hit
  have zw : z ≠ w := by
    rintro rfl
    exact listBefore_ne s.e.step (h.one af s.e.step.1 fw s.e.step.2.1 ft)
  rcases listBefore_total (paths := rows) s.m.step.2.1 hit zw with step | step
  · exact h.miss jf step prev s.ja.symm af s.e.step.1 s.e.step.2.1
  exact h.miss s.ja step s.e.step jf.symm af.symm fw ft

include q budget

theorem fourth_clash (af : a ≠ f) (df : d ≠ f) (live : (T f).Nonempty)
    (tw : Before rows f t w) : False := by
  have diff := listBefore_ne tw
  have ad : a ≠ d := by
    rintro rfl
    exact diff (h.one af s.e.step.2.1 tw.1 q.e.step.2.1 tw.2.1)
  have jf : j ≠ f := by rintro rfl; exact s.terminal_off_middle h tw.1
  have fi : i ≠ f := by rintro rfl; exact s.terminal_off_first h tw.1
  have cf : c ≠ f := by rintro rfl; exact q.terminal_off_middle h tw.2.1
  have bf : b ≠ f := by rintro rfl; exact q.terminal_off_first h tw.2.1
  have ic : i ≠ c := by
    intro e
    have hit : x ∈ rows c := e ▸ s.l.step.1
    exact listBefore_ne q.l.step (h.one q.ij q.l.step.1 hit q.l.step.2.1 q.m.step.1)
  have id : i ≠ d := fun e => q.absent h (e ▸ s.l.step.1)
  have bj : b ≠ j := by
    intro e
    have hit : x ∈ rows j := e ▸ q.l.step.1
    exact listBefore_ne s.l.step (h.one s.ij s.l.step.1 hit s.l.step.2.1 s.m.step.1)
  have ba : b ≠ a := fun e => s.absent h (e ▸ q.l.step.1)
  have jd : j ≠ d := fun e =>
    s.fourth_off_middle h af tw.1 tw.2.1 diff (e.symm ▸ q.e.step.2.1)
  have ca : c ≠ a := fun e =>
    q.fourth_off_middle h df tw.2.1 tw.1 diff.symm (e.symm ▸ s.e.step.2.1)
  have last : Trip src T T t w [f.val+2] 1 := .single live (h.project tw)
  have ij := s.ij
  have ja := s.ja
  have ia := s.apart h
  have bc := q.ij
  have cd := q.ja
  have bd := q.apart h
  by_cases jc : j = c
  · subst c
    have yu := h.fork s.ij q.ij s.l.step q.l.step s.m.step.1 q.m.step.1
    subst u
    have rev := q.m.flip h z (.inr s.m.step)
    refine ((rev.join (s.e.go h)).join last).clash h.original q.e.live (h.project q.e.step) (by omega) ?_
    simp [← Fin.ext_iff]; grind only
  by_cases ib : i = b
  · subst b
    have rev := q.l.pair h q.m (by omega) y (.inr s.l.step)
    refine ((((rev).join (s.m.go h)).join (s.e.go h)).join last).clash
      h.original q.e.live (h.project q.e.step) (by omega) ?_
    simp [← Fin.ext_iff]; grind only
  have rev := q.l.pair h q.m (by omega) x (.inl rfl)
  refine (((((rev).join (s.l.go h)).join (s.m.go h)).join (s.e.go h)).join last).clash
    h.original q.e.live (h.project q.e.step) (by omega) ?_
  simp [← Fin.ext_iff]; grind only

/-- From one start, the label of an additional live path already
determines the endpoint. Each chain must enter on a different path
from this additional label. -/
theorem fourth_unique (af : a ≠ f) (df : d ≠ f) (live : (T f).Nonempty)
    (ft : t ∈ rows f) (fw : w ∈ rows f) : t = w := by
  by_contra ne
  rcases listBefore_total (paths := rows) ft fw ne with step | step
  · exact s.fourth_clash h budget q af df live step
  exact q.fourth_clash h budget s df af live step

end OnlineReachabilityPreservers.Crossing.Chain
