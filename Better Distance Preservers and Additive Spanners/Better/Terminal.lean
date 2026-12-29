import Better.History
namespace Better.Balls
open Finset
variable {V : Type*} [Fintype V] {G H : SimpleGraph V} {a b D E K F Q₀ Z : ℕ}
  {I : Initial G H a b D E K F Q₀ Z} {c x y : V} {n : ℕ} {P : Ledger V}
  {W : OrderPlan I} {q : Piece V}

/-- Only an interval ending at the destination can stop strictly inside
the doubled ball. -/
theorem Track.inner_end (t : Track I x y n) (hq : q ∈ t.Q)
    (h : G.edist q.center (t.w.atV q.b) < ↑(2*I.R q.center : ℕ)) :
    q.b = n ∧ t.w.atV q.b = y := by
  have l := t.legal q hq
  rcases last_or_layer t.w l.bound (t.end_in hq) l.maximal with rim|stop
  · exact (h.ne (in_layer.mp rim)).elim
  exact ⟨stop.1,by rw [stop.1,t.w.last]⟩

theorem Generated.origins (run : Generated I W P) {p : V × V} (hp : p ∈ P c) :
    ∃ (x y : V) (n : ℕ) (t : Track I x y n) (q : Piece V) (B : Ledger V),
      Generated I W B ∧ t.buy B ≤ P ∧ Free G I.B x ∧ Free G I.B y ∧
      W.key (W.owner x) ≤ W.key (W.owner y) ∧ t.Avoid ∧
      ¬Price G H B x y (n+allowance b D F) ∧ q ∈ t.Q ∧ q.center = c ∧
      (t.w.atV q.a,t.w.atV q.b) = p := by
  induction run with
  | empty => simp at hp
  | buy prev t fx fy order av viol ih =>
    rcases (t.bought _ _ _).mp hp with old|new
    · obtain ⟨u,v,m,w,r,B,h,le,more⟩ := ih old
      exact ⟨u,v,m,w,r,B,h,le.trans (t.buy_mono _),more⟩
    obtain ⟨r,hr,eq,e⟩ := (t.has_ticket _ _).mp new
    exact ⟨_,_,_,t,r,_,prev,le_rfl,fx,fy,order,av,viol,hr,eq,e⟩

theorem Generated.core (run : Generated I W P) {p : V × V} (hp : p ∈ P c) :
    p.1 ∈ ball G c (I.R c) ∧ p.1 ≠ p.2 ∧
      ∃ u, G.Adj p.1 u ∧ ¬H.Adj p.1 u := by
  obtain ⟨_,_,_,t,r,_,_,_,_,_,_,_,_,hr,rfl,rfl⟩ := run.origins hp
  have z := t.legal r hr
  refine ⟨z.start,?_,_,mem_arcs.mp (t.w.step _ (z.nonempty.trans_le z.bound)),
    (mem_missing.mp (t.starts r hr)).2⟩
  have d := segment_distance t.dist t.w z.nonempty.le z.bound
  intro eq
  change t.w.atV r.a = t.w.atV r.b at eq
  rw [eq,SimpleGraph.edist_self] at d
  have e : r.b-r.a = 0 := by exact_mod_cast d.symm
  exact (Nat.sub_pos_of_lt z.nonempty).ne' e

/-- A purchase with destination in c's ball exposes a completely new
source ball d to c. The test uses the actual ledger before the purchase. -/
theorem Track.new_origin (t : Track I x y n) {d : V}
    (viol : ¬Price G H P x y (n+allowance b D F))
    (hc : c ∈ I.C) (hd : d ∈ I.C) (hx : x ∈ I.region d) (hy : y ∈ I.region c) :
    Disjoint (I.region d) (I.score P c) ∧ I.region d ⊆ I.score (t.buy P) c := by
  constructor
  · apply disjoint_left.mpr
    intro z hz old
    have short := bridge (I := I) (s := ⟨0,0,d⟩) (q := ⟨0,0,c⟩)
      (u := x) (v := y) hc hd hx hy hz old t.dist
    exact viol (short.weaken (by unfold allowance reachCost; omega))
  intro z hz
  exact Initial.scored.mpr ⟨y,hy,d,hd,hz,x,hx,n,t.dist,t.fixed P⟩

/-- Count only tickets whose second endpoint is strictly inside the
outer boundary. Every other ticket has to cross any chosen intermediate layer. -/
noncomputable def innerPairs (I : Initial G H a b D E K F Q₀ Z) (P : Ledger V) (c : V) := by
  classical exact (P c).filter fun p => G.edist c p.2 < ↑(2*I.R c : ℕ)

theorem inner_mem {p : V × V} :
    p ∈ innerPairs I P c ↔ p ∈ P c ∧ G.edist c p.2 < ↑(2*I.R c : ℕ) := by
  classical simp [innerPairs]

theorem Track.inner_cases (t : Track I x y n) (P : Ledger V) (c : V) :
    innerPairs I (t.buy P) c ⊆ innerPairs I P c ∨
      (y ∈ I.region c ∧ (innerPairs I (t.buy P) c).card ≤ (innerPairs I P c).card + 1) := by
  classical
  by_cases old : innerPairs I (t.buy P) c ⊆ innerPairs I P c
  · exact Or.inl old
  obtain ⟨p,hp,hs⟩ := not_subset.mp old
  obtain ⟨m,g⟩ := inner_mem.mp hp
  have new := ((t.bought P c p).mp m).resolve_left (fun h => hs (inner_mem.mpr ⟨h,g⟩))
  obtain ⟨r,hr,rfl,rfl⟩ := (t.has_ticket c p).mp new
  have eq := (t.inner_end hr g).2
  right
  refine ⟨by rw [← eq]; exact t.end_in hr,?_⟩
  have inc : innerPairs I (t.buy P) r.center ⊆
      insert (t.w.atV r.a,t.w.atV r.b) (innerPairs I P r.center) := by
    intro p hp
    obtain ⟨m,g⟩ := inner_mem.mp hp
    rcases (t.bought P r.center p).mp m with first|add
    · exact mem_insert_of_mem (inner_mem.mpr ⟨first,g⟩)
    obtain ⟨u,hu,e,rfl⟩ := (t.has_ticket _ _).mp add
    rw [t.inject hu hr e]
    exact mem_insert_self _ _
  exact (card_le_card inc).trans (card_insert_le _ _)
end Better.Balls
