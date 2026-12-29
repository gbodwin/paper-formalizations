import Better.Prices
namespace Better.Balls
open Finset
variable {V : Type*} [Fintype V] {G H : SimpleGraph V} {a b D E K F Q₀ Z : ℕ} {x y : V} {n : ℕ}
  {I : Initial G H a b D E K F Q₀ Z} {P : Ledger V}

def reachCost (b D F : ℕ) := 8*F*b^3*multiplicity D + 6*radiusCost b D
def allowance (b D F : ℕ) := 2*reachCost b D F

/-- A cluster-preserved point can use a different vertex of a shared
cluster as witness. Both short detours are included here. -/
theorem bridge {q s : Piece V} {z u v : V} (hq : q.center ∈ I.C) (hs : s.center ∈ I.C)
    (hu : u ∈ I.area s) (hv : v ∈ I.area q) (hz : z ∈ I.area s)
    (old : z ∈ I.score P q.center) (d : G.edist u v = n) :
    Price G H P u v (n+6*radiusCost b D) := by
  obtain ⟨j,hj,k,hk,hzk,i,hi,m,eq,paid⟩ := Initial.scored.mp old
  let R := radiusCost b D
  have ui : H.edist u i ≤ ↑(R+R) :=
    combine (I.cheapC _ hs _ hu _ hz) (I.cheapC _ hk _ hzk _ hi) le_rfl
  have jv : H.edist j v ≤ R := I.cheapC _ hq _ hj _ hv
  have iu : G.edist i u ≤ ↑(R+R) := by
    rw [SimpleGraph.edist_comm]
    exact (SimpleGraph.edist_anti I.sub).trans ui
  have vj : G.edist v j ≤ R := by
    rw [SimpleGraph.edist_comm]
    exact (SimpleGraph.edist_anti I.sub).trans jv
  have upper := combine (combine iu d.le le_rfl) vj le_rfl
  rw [eq,ENat.natCast_le_natCast] at upper
  change Price G H P u v (n+6*R)
  exact .add (.add (.real ui) paid le_rfl) (.real jv) (by omega)

namespace Track
variable (t : Track I x y n) {q : Piece V}

def LeftOK (P : Ledger V) (q : Piece V) :=
  Price G H P x (t.w.atV q.a) (q.a+reachCost b D F)

def RightOK (P : Ledger V) (q : Piece V) :=
  Price G H P (t.w.atV q.a) y (n-q.a+reachCost b D F)

theorem prefix_new (hb : 0 < b) (he : 0 < Z) (hq : q ∈ t.Q)
    (no : ¬t.LeftOK P q) :
    quota b Z D ≤ I.massOf (t.pre q) ∧
    ∀ s ∈ t.pre q, ∀ z ∈ I.area s, z ∉ I.score P q.center := by
  have m := t.legal q hq
  constructor
  · apply t.enough_pre
    by_contra! low
    apply no
    exact (Price.real (G := G) (P := P) (t.approach hb he hq low)).weaken (by unfold reachCost; omega)
  intro s hs z hz old
  obtain ⟨mem,low⟩ := mem_filter.mp hs
  obtain ⟨inQ,_,ord⟩ := mem_filter.mp mem
  have u := t.legal s inQ
  have le := u.nonempty.le.trans ord
  have dist := segment_distance t.dist t.w le (m.nonempty.le.trans m.bound)
  have path := bridge (q := q) (s := s) m.selected u.selected (t.start_in inQ)
    (t.start_in hq) hz old dist
  exact no (Price.add (.real (t.approach hb he inQ low)) path (by unfold reachCost; omega))

theorem suffix_new (hb : 0 < b) (he : 0 < Z) (hq : q ∈ t.Q)
    (no : ¬t.RightOK P q) :
    quota b Z D ≤ I.massOf (t.suf q) ∧
    ∀ s ∈ t.suf q, ∀ z ∈ I.area s, z ∉ I.score P q.center := by
  have m := t.legal q hq
  have ab := m.nonempty
  have bn := m.bound
  constructor
  · apply t.enough_suf
    by_contra! low
    have cheap := t.near_start hq (t.end_in hq)
    exact no (Price.add (.real cheap) (.real (t.depart hb he hq low)) (by unfold reachCost; omega))
  intro s hs z hz old
  obtain ⟨mem,low⟩ := mem_filter.mp hs
  obtain ⟨inQ,ord,sn⟩ := mem_filter.mp mem
  have u := t.legal s inQ
  have le := (ab.le.trans ord).trans u.nonempty.le
  have dist := segment_distance t.dist t.w le sn
  rw [SimpleGraph.edist_comm] at dist
  have path := bridge (q := q) (s := s) m.selected u.selected (t.end_in inQ)
    (t.start_in hq) hz old dist
  exact no (Price.add path.rev (.real (t.depart hb he inQ low)) (by unfold reachCost; omega))

/-- Lemma 22 in a one-sided form. The side chosen for each charge has
both enough total volume and no already scored vertex. -/
theorem lemma_twenty_two (hb : 0 < b) (he : 0 < Z) (hq : q ∈ t.Q)
    (viol : ¬Price G H P x y (n+allowance b D F)) :
    ∃ S ⊆ t.Q, quota b Z D ≤ I.massOf S ∧
      ∀ s ∈ S, ∀ z ∈ I.area s, z ∉ I.score P q.center := by
  by_cases ok : t.LeftOK P q
  · have no : ¬t.RightOK P q := by
      intro out
      have m := t.legal q hq
      have := m.nonempty.le.trans m.bound
      exact viol (Price.add ok out (by unfold allowance; omega))
    exact ⟨t.suf q,fun _ h => (mem_filter.mp (mem_filter.mp h).1).1,t.suffix_new hb he hq no⟩
  exact ⟨t.pre q,fun _ h => (mem_filter.mp (mem_filter.mp h).1).1,t.prefix_new hb he hq ok⟩

theorem gain (hb : 0 < b) (he : 0 < Z) (hq : q ∈ t.Q)
    (viol : ¬Price G H P x y (n+allowance b D F)) :
    (I.score P q.center).card * multiplicity D + quota b Z D ≤
      (I.score (t.buy P) q.center).card * multiplicity D := by
  classical
  obtain ⟨S,sub,vol,new⟩ := t.lemma_twenty_two hb he hq viol
  have inc : S.biUnion I.area ⊆ I.score (t.buy P) q.center \ I.score P q.center := by
    intro z hz
    obtain ⟨s,hs,m⟩ := mem_biUnion.mp hz
    exact mem_sdiff.mpr ⟨t.lemma_twenty_three P hq (sub hs) m,new s hs z m⟩
  have grow := (vol.trans (t.lemma_twenty hb sub)).trans
    (Nat.mul_le_mul_right _ (card_le_card inc))
  apply (Nat.add_le_add_left grow _).trans
  rw [Nat.add_comm,← Nat.add_mul,card_sdiff_add_card_eq_card (I.score_mono _ (t.buy_mono P))]
end Track
end Better.Balls
