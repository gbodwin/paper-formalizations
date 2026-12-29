import InitRate
namespace Better.Balls
open Finset
variable {V : Type*} [Fintype V] {G H J : SimpleGraph V} {a b D E K F Q₀ Z : ℕ}
  {I : Initial G H a b D E K F Q₀ Z} {x y c : V} {n : ℕ} {P : Ledger V}

def Initial.Touches (I : Initial G H a b D E K F Q₀ Z) (c d : V) :=
  ∃ v, v ∈ I.region c ∧ v ∈ I.region d

noncomputable def Initial.pool (I : Initial G H a b D E K F Q₀ Z) (P : Ledger V) (c : V) :
    Finset V := by
  classical exact univ.filter fun z => ∃ d ∈ I.C, I.Touches c d ∧ z ∈ I.score P d

theorem Initial.pool_mem {z : V} : z ∈ I.pool P c ↔
    ∃ d ∈ I.C, I.Touches c d ∧ z ∈ I.score P d := by
  classical simp [Initial.pool]

theorem Initial.pool_mono (I : Initial G H a b D E K F Q₀ Z) (c : V)
    {P' : Ledger V} (h : P ≤ P') : I.pool P c ⊆ I.pool P' c := by
  intro z hz
  obtain ⟨d,hd,l,m⟩ := Initial.pool_mem.mp hz
  exact Initial.pool_mem.mpr ⟨d,hd,l,I.score_mono d h m⟩

theorem pool_bridge {q s : Piece V} {z u v : V} (hc : c ∈ I.C) (hit : I.Touches c q.center)
    (hq : q.center ∈ I.C) (hs : s.center ∈ I.C)
    (hu : u ∈ I.area s) (hv : v ∈ I.area q) (hz : z ∈ I.area s)
    (old : z ∈ I.pool P c) (d : G.edist u v = n) :
    Price G H P u v (n+10*radiusCost b D) := by
  obtain ⟨f,hf,⟨w,wc,wf⟩,score⟩ := Initial.pool_mem.mp old
  obtain ⟨r,rc,rq⟩ := hit
  obtain ⟨j,hj,k,hk,hzk,i,hi,m,eq,paid⟩ := Initial.scored.mp score
  let R := radiusCost b D
  have ui : H.edist u i ≤ ↑(R+R) :=
    combine (I.cheapC _ hs _ hu _ hz) (I.cheapC _ hk _ hzk _ hi) le_rfl
  have jv : H.edist j v ≤ ↑(R+R+R) :=
    combine (combine (I.cheapC _ hf _ hj _ wf) (I.cheapC _ hc _ wc _ rc) le_rfl)
      (I.cheapC _ hq _ rq _ hv) le_rfl
  have iu : G.edist i u ≤ ↑(R+R) := by
    rw [SimpleGraph.edist_comm]
    exact (SimpleGraph.edist_anti I.sub).trans ui
  have vj : G.edist v j ≤ ↑(R+R+R) := by
    rw [SimpleGraph.edist_comm]
    exact (SimpleGraph.edist_anti I.sub).trans jv
  have upper := combine (combine iu d.le le_rfl) vj le_rfl
  rw [eq,ENat.natCast_le_natCast] at upper
  change Price G H P u v (n+10*R)
  exact .add (.add (.real ui) paid le_rfl) (.real jv) (by omega)

def poolReach (b D F : ℕ) := 8*F*b^3*multiplicity D + 10*radiusCost b D
namespace Track
variable (t : Track I x y n) {q : Piece V}
def pool_LeftOK (P : Ledger V) (q : Piece V) :=
  Price G H P x (t.w.atV q.a) (q.a+poolReach b D F)

def pool_RightOK (P : Ledger V) (q : Piece V) :=
  Price G H P (t.w.atV q.a) y (n-q.a+poolReach b D F)

theorem pool_prefix_new (hb : 0 < b) (he : 0 < Z) (hc : c ∈ I.C) (hit : I.Touches c q.center) (hq : q ∈ t.Q)
    (no : ¬t.pool_LeftOK P q) :
    quota b Z D ≤ I.massOf (t.pre q) ∧
    ∀ s ∈ t.pre q, ∀ z ∈ I.area s, z ∉ I.pool P c := by
  have m := t.legal q hq
  constructor
  · apply t.enough_pre
    by_contra! low
    apply no
    exact (Price.real (G := G) (P := P) (t.approach hb he hq low)).weaken (by unfold poolReach; omega)
  intro s hs z hz old
  obtain ⟨mem,low⟩ := mem_filter.mp hs
  obtain ⟨inQ,_,ord⟩ := mem_filter.mp mem
  have u := t.legal s inQ
  have le := u.nonempty.le.trans ord
  have dist := segment_distance t.dist t.w le (m.nonempty.le.trans m.bound)
  have path := pool_bridge (q := q) (s := s) hc hit m.selected u.selected (t.start_in inQ)
    (t.start_in hq) hz old dist
  exact no (Price.add (.real (t.approach hb he inQ low)) path (by unfold poolReach; omega))

theorem pool_suffix_new (hb : 0 < b) (he : 0 < Z) (hc : c ∈ I.C) (hit : I.Touches c q.center) (hq : q ∈ t.Q)
    (no : ¬t.pool_RightOK P q) :
    quota b Z D ≤ I.massOf (t.suf q) ∧
    ∀ s ∈ t.suf q, ∀ z ∈ I.area s, z ∉ I.pool P c := by
  have m := t.legal q hq
  have ab := m.nonempty
  have bn := m.bound
  constructor
  · apply t.enough_suf
    by_contra! low
    have cheap := t.near_start hq (t.end_in hq)
    exact no (Price.add (.real cheap) (.real (t.depart hb he hq low)) (by unfold poolReach; omega))
  intro s hs z hz old
  obtain ⟨mem,low⟩ := mem_filter.mp hs
  obtain ⟨inQ,ord,sn⟩ := mem_filter.mp mem
  have u := t.legal s inQ
  have le := (ab.le.trans ord).trans u.nonempty.le
  have dist := segment_distance t.dist t.w le sn
  rw [SimpleGraph.edist_comm] at dist
  have path := pool_bridge (q := q) (s := s) hc hit m.selected u.selected (t.end_in inQ)
    (t.start_in hq) hz old dist
  exact no (Price.add path.rev (.real (t.depart hb he inQ low)) (by unfold poolReach; omega))

/-- Lemma 22 in a one-sided form. The side chosen for each charge has
both enough total volume and no already scored vertex. -/
theorem pool_lemma_twenty_two (hb : 0 < b) (he : 0 < Z) (hc : c ∈ I.C) (hit : I.Touches c q.center) (hq : q ∈ t.Q)
    (viol : ¬Price G H P x y (n+2*poolReach b D F)) :
    ∃ S ⊆ t.Q, quota b Z D ≤ I.massOf S ∧
      ∀ s ∈ S, ∀ z ∈ I.area s, z ∉ I.pool P c := by
  by_cases ok : t.pool_LeftOK P q
  · have no : ¬t.pool_RightOK P q := by
      intro out
      have m := t.legal q hq
      have := m.nonempty.le.trans m.bound
      exact viol (Price.add ok out (by unfold poolReach; omega))
    exact ⟨t.suf q,fun _ h => (mem_filter.mp (mem_filter.mp h).1).1,t.pool_suffix_new hb he hc hit hq no⟩
  exact ⟨t.pre q,fun _ h => (mem_filter.mp (mem_filter.mp h).1).1,t.pool_prefix_new hb he hc hit hq ok⟩

theorem pool_gain (hb : 0 < b) (he : 0 < Z) (hc : c ∈ I.C) (hit : I.Touches c q.center) (hq : q ∈ t.Q)
    (viol : ¬Price G H P x y (n+2*poolReach b D F)) :
    (I.pool P c).card * multiplicity D + quota b Z D ≤
      (I.pool (t.buy P) c).card * multiplicity D := by
  classical
  obtain ⟨S,sub,vol,new⟩ := t.pool_lemma_twenty_two hb he hc hit hq viol
  have inc : S.biUnion I.area ⊆ I.pool (t.buy P) c \ I.pool P c := by
    intro z hz
    obtain ⟨s,hs,m⟩ := mem_biUnion.mp hz
    exact mem_sdiff.mpr ⟨Initial.pool_mem.mpr ⟨q.center,(t.legal q hq).selected,hit,t.lemma_twenty_three P hq (sub hs) m⟩,new s hs z m⟩
  have grow := (vol.trans (t.lemma_twenty hb sub)).trans
    (Nat.mul_le_mul_right _ (card_le_card inc))
  apply (Nat.add_le_add_left grow _).trans
  rw [Nat.add_comm,← Nat.add_mul,card_sdiff_add_card_eq_card (I.pool_mono _ (t.buy_mono P))]
end Track
end Better.Balls
