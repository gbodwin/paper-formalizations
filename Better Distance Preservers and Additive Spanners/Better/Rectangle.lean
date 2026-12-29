import Better.History
namespace Better.Balls
open Finset
variable {V : Type*} [Fintype V] {G H J : SimpleGraph V} {a b D E K F Q₀ Z : ℕ}
  {I : Initial G H a b D E K F Q₀ Z} {x y : V} {n : ℕ} {P : Ledger V}

/-- A cheap pair in the actual virtual graph. -/
noncomputable def Initial.closePairs (_I : Initial G H a b D E K F Q₀ Z) (P : Ledger V) :
    Finset (V × V) := by
  classical
  exact univ.filter fun p => ∃ m : ℕ, G.edist p.1 p.2 = m ∧
    Price G H P p.1 p.2 (m+4*radiusCost b D)

theorem Initial.close_iff {z u : V} : (z,u) ∈ I.closePairs P ↔
    ∃ m : ℕ, G.edist z u = m ∧ Price G H P z u (m+4*radiusCost b D) := by
  classical simp [closePairs]

theorem Initial.close_mono {P' : Ledger V} (I : Initial G H a b D E K F Q₀ Z)
    (le : P ≤ P') : I.closePairs P ⊆ I.closePairs P' := by
  rintro ⟨z,u⟩ h
  obtain ⟨m,d,p⟩ := Initial.close_iff.mp h
  exact Initial.close_iff.mpr ⟨m,d,p.mono le⟩

namespace Track
variable (t : Track I x y n)

theorem cross_gain (hb : 0 < b) (hz : 0 < Z)
    (viol : ¬Price G H P x y (n+allowance b D F))
    {q s : Piece V} (hq : q ∈ t.Q) (hs : s ∈ t.Q)
    (pre : I.massOf (t.prior q) < quota b Z D)
    (suf : I.massOf (t.later s) < quota b Z D)
    {z u : V} (zl : z ∈ I.area q) (ur : u ∈ I.area s) :
    (z,u) ∈ I.closePairs (t.buy P) ∧ (z,u) ∉ I.closePairs P := by
  have left := t.approach hb hz hq pre
  have right := t.depart hb hz hs suf
  have ls := t.legal s hs
  have sb := ls.bound
  have ord : q.a ≤ s.b := by
    by_contra! bad
    have sub : t.prior s ⊆ t.prior q := by
      intro r hr
      obtain ⟨f,g,h⟩ := mem_filter.mp hr
      exact mem_filter.mpr ⟨f,g,h.trans (ls.nonempty.le.trans bad.le)⟩
    have l := t.approach hb hz hs (lt_of_le_of_lt (I.mass_mono sub) pre)
    have j := t.near_start hs (t.end_in hs)
    have := ls.nonempty
    exact viol (.add (.add (.real l) (.real j) le_rfl) (.real right)
      (by unfold allowance reachCost; omega))
  have h1 := t.near_start hq zl
  have h2 : H.edist (t.w.atV s.b) u ≤ radiusCost b D := I.cheapC _ ls.selected _ (t.end_in hs) _ ur
  have g1 := (SimpleGraph.edist_anti I.sub).trans h1
  have g2 := (SimpleGraph.edist_anti I.sub).trans h2
  have dist := segment_distance t.dist t.w ord sb
  rw [SimpleGraph.edist_comm] at g1 h1
  have zu := combine (combine g1 dist.le le_rfl) g2 le_rfl
  obtain ⟨m,d,up⟩ := ENat.le_natCast_iff.mp zu
  rw [SimpleGraph.edist_comm] at g1 g2
  have low := combine (combine g1 d.le le_rfl) g2 le_rfl
  rw [dist,ENat.natCast_le_natCast] at low
  constructor
  · have mid := t.exact_after P _ _ ord sb (t.at_left hq) (t.at_right hs)
    exact Initial.close_iff.mpr ⟨m,d,.add (.add (.real h1) mid le_rfl) (.real h2) (by omega)⟩
  intro old
  obtain ⟨k,eq,r⟩ := Initial.close_iff.mp old
  have km : k = m := by exact_mod_cast eq.symm.trans d
  subst k
  exact viol (.add (.add (.add (.real left) (Price.real h1).rev le_rfl) r le_rfl)
    (.add (Price.real h2).rev (.real right) le_rfl) (by unfold allowance reachCost; omega))

/-- A full purchase consumes a previously untouched rectangle of ordered pairs. -/
theorem rectangle (hb : 0 < b) (hz : 0 < Z)
    (viol : ¬Price G H P x y (n+allowance b D F)) :
    ∃ U T : Finset V, b^3*Z ≤ U.card ∧ b^3*Z ≤ T.card ∧
      ∀ z ∈ U, ∀ u ∈ T, (z,u) ∈ I.closePairs (t.buy P) ∧ (z,u) ∉ I.closePairs P := by
  classical
  have high : quota b Z D ≤ I.massOf (t.interval 0 n) := by
    by_contra! low
    have p := t.cheap_interval hb hz 0 n (Nat.zero_le _) le_rfl t.at_zero t.at_end low.le
    rw [t.w.first,t.w.last,Nat.sub_zero] at p
    exact viol ((Price.real p).weaken (by unfold allowance reachCost; omega))
  let S := t.pre ⟨n,n,x⟩
  let T := t.suf ⟨0,0,y⟩
  have vol (A : Finset (Piece V)) (sub : A ⊆ t.Q) (big : quota b Z D ≤ I.massOf A) :
      b^3*Z ≤ (A.biUnion I.area).card :=
    Nat.le_of_mul_le_mul_right (big.trans (t.lemma_twenty hb sub))
      (show 0 < multiplicity D by unfold multiplicity; omega)
  refine ⟨S.biUnion I.area,T.biUnion I.area,
    vol S (fun _ h => (mem_filter.mp (mem_filter.mp h).1).1) (t.enough_pre _ high),
    vol T (fun _ h => (mem_filter.mp (mem_filter.mp h).1).1) (t.enough_suf _ high),?_⟩
  intro z hz' u hu
  obtain ⟨q,hq,l⟩ := mem_biUnion.mp hz'
  obtain ⟨s,hs,r⟩ := mem_biUnion.mp hu
  exact t.cross_gain hb hz viol (mem_filter.mp (mem_filter.mp hq).1).1
    (mem_filter.mp (mem_filter.mp hs).1).1 (mem_filter.mp hq).2 (mem_filter.mp hs).2 l r

theorem pair_gain (hb : 0 < b) (hz : 0 < Z)
    (viol : ¬Price G H P x y (n+allowance b D F)) :
    (I.closePairs P).card + (b^3*Z)^2 ≤ (I.closePairs (t.buy P)).card := by
  classical
  obtain ⟨U,T,hu,ht,cross⟩ := t.rectangle hb hz viol
  have sub : U ×ˢ T ⊆ I.closePairs (t.buy P) \ I.closePairs P := by
    rintro ⟨z,u⟩ h
    exact mem_sdiff.mpr (cross _ (mem_product.mp h).1 _ (mem_product.mp h).2)
  have h := card_le_card sub
  rw [card_product] at h
  rw [Nat.add_comm,sq]
  exact (Nat.add_le_add_right ((Nat.mul_le_mul hu ht).trans h) _).trans
    (card_sdiff_add_card_eq_card (I.close_mono (t.buy_mono _))).le
end Track
end Better.Balls
