import Better.Exclusions
namespace Better.Balls
open Finset
variable {V : Type*} [Fintype V] {G H : SimpleGraph V} {a b D E K F Q₀ Z : ℕ}
  {I : Initial G H a b D E K F Q₀ Z} {x y : V} {n : ℕ} {P : Ledger V} {W : OrderPlan I}

def Outer (I : Initial G H a b D E K F Q₀ Z) (P : Ledger V) :=
  ∀ c, ∀ p ∈ P c, ↑(2*I.R c : ℕ) ≤ G.edist c p.2

def Track.ToRim (t : Track I x y n) :=
  ∀ q ∈ t.Q, ↑(2*I.R q.center : ℕ) ≤ G.edist q.center (t.w.atV q.b)

theorem Track.keep_outer (t : Track I x y n) (rim : t.ToRim) (prior : Outer I P) :
    Outer I (t.buy P) := by
  intro c p mem
  rcases (t.bought P c p).mp mem with h|h
  · exact prior c p h
  obtain ⟨q,hq,rfl,rfl⟩ := (t.has_ticket c p).mp h
  exact rim q hq

/-- A strict cut keeps the original maximal intervals to its left.
Every retained interval stopped before the old destination. -/
theorem Track.prefix (t : Track I x y n) (av : t.Avoid) {i : ℕ}
    (cut : t.Cut i) (lt : i < n) :
    ∃ s : Track I x (t.w.atV i) i, s.Avoid ∧ s.ToRim := by
  let w := t.w.pre i lt.le
  let T := t.Q.filter fun q => q.b ≤ i
  have dist := segment_distance t.dist t.w (Nat.zero_le i) lt.le
  rw [t.w.first,Nat.sub_zero] at dist
  have good (q) (hq : q ∈ T) : Legal w I.C I.R q := by
    obtain ⟨m,e⟩ := mem_filter.mp hq
    have h := t.legal q m
    exact ⟨h.selected,h.start,h.nonempty,e,h.contains,fun l => h.maximal (l.trans lt)⟩
  have starts (q) (hq : q ∈ T) : q.a ∈ missing H w :=
    mem_missing.mpr ⟨(good q hq).nonempty.trans_le (good q hq).bound,
      (mem_missing.mp (t.starts q (mem_filter.mp hq).1)).2⟩
  have cov (j) (hj : j ∈ missing H w) : ∃ q ∈ T, q.a ≤ j ∧ j < q.b := by
    obtain ⟨l,m⟩ := mem_missing.mp hj
    obtain ⟨q,hq,left,right⟩ := t.cover j (mem_missing.mpr ⟨l.trans lt,m⟩)
    exact ⟨q,mem_filter.mpr ⟨hq,(cut q hq).resolve_right (by omega)⟩,left,right⟩
  have sub : T ⊆ t.Q := filter_subset _ _
  refine ⟨⟨w,T,dist,good,starts,fun q h s g => t.ord q (sub h) s (sub g),cov,
    fun _ h _ g => t.inject (sub h) (sub g)⟩,fun j hj => av j (hj.trans lt),?_⟩
  intro q hq
  apply le_of_not_gt
  intro inside
  exact ((good q hq).bound.trans_lt lt).ne (t.inner_end (sub hq) inside).1

/-- The omitted final segment requires only the initialized cluster
diameter. Its start is free even in a mixed cover. -/
theorem Track.trim (t : Track I x y n) (av : t.Avoid) (fy : Free G I.B y) :
    ∃ z i, ∃ s : Track I x z i, i ≤ n ∧ Free G I.B z ∧ s.Avoid ∧ s.ToRim ∧
      H.edist z y ≤ ↑(radiusCost b D) := by
  by_cases h : t.ToRim
  · exact ⟨y,n,t,le_rfl,fy,av,h,by simp⟩
  unfold ToRim at h
  push Not at h
  obtain ⟨q,hq,lt⟩ := h
  obtain ⟨last,eq⟩ := t.inner_end hq lt
  have endIn := t.end_in hq
  rw [eq] at endIn
  have step := (t.legal q hq).nonempty.trans_le (t.legal q hq).bound
  obtain ⟨s,avoid,outer⟩ := t.prefix av (t.at_left hq) step
  refine ⟨_,_,s,step.le,?_,avoid,outer,I.cheapC _ (t.legal q hq).selected
    _ (t.start_in hq) _ endIn⟩
  intro c r hc inside
  exact (mem_missing.mp (t.starts q hq)).2
    (av q.a step c r hc (in_ball.mpr inside.le) (inner_step inside (mem_arcs.mp (t.w.step _ step))))

end Better.Balls
