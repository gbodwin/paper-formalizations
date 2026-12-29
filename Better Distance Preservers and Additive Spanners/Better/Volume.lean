import Better.Tracks
namespace Better.Balls
open Finset
variable {V : Type*} [Fintype V] {G H : SimpleGraph V} {a b D E K F Q₀ Z : ℕ} {x y : V} {n : ℕ}
  {I : Initial G H a b D E K F Q₀ Z}

noncomputable def Initial.area (I : Initial G H a b D E K F Q₀ Z) (q : Piece V) :=
  ball G q.center (2*I.R q.center)

noncomputable def Initial.massOf (I : Initial G H a b D E K F Q₀ Z) (S : Finset (Piece V)) :=
  ∑ q ∈ S, (I.area q).card

def radiusCost (b D : ℕ) := 8*(b^3*D)
def multiplicity (D : ℕ) := 16*D+1
def quota (b Z D : ℕ) := b^3*Z*multiplicity D

namespace Track
variable (t : Track I x y n) {q s : Piece V} {v : V}

theorem start_in (hq : q ∈ t.Q) : t.w.atV q.a ∈ I.area q :=
  (t.legal q hq).contains _ le_rfl (t.legal q hq).nonempty.le

theorem end_in (hq : q ∈ t.Q) : t.w.atV q.b ∈ I.area q :=
  (t.legal q hq).contains _ (t.legal q hq).nonempty.le le_rfl

theorem near_start (hq : q ∈ t.Q) (hv : v ∈ I.area q) :
    H.edist (t.w.atV q.a) v ≤ ↑(radiusCost b D) :=
  I.cheapC _ (t.legal q hq).selected _ (t.start_in hq) _ hv

theorem slot_ne (hb : 0 < b) (hq : q ∈ t.Q) (hs : s ∈ t.Q) (ord : q.b ≤ s.a)
    (hv : v ∈ I.area q) (hu : v ∈ I.area s) :
    q.a / b^3 % multiplicity D ≠ s.a / b^3 % multiplicity D := by
  have p := t.legal q hq
  have r := t.legal s hs
  have bound := r.bound
  have order := r.nonempty
  have start := p.nonempty
  have long := p.long t.dist (by omega)
  have rad := (I.radius _ p.selected).1
  have dist := t.near_start hs hu
  rw [SimpleGraph.edist_comm] at dist
  have gap := (SimpleGraph.edist_anti I.sub).trans
    (combine (t.near_start hq hv) dist (le_refl _))
  rw [segment_distance t.dist t.w (by omega) (by omega)] at gap
  have diff := ENat.natCast_le_natCast.mp gap
  have lo : q.a / b^3 + 1 ≤ s.a / b^3 := by
    rw [← Nat.add_mul_div_left q.a 1 (pow_pos hb 3),mul_one]
    exact Nat.div_le_div_right (by omega)
  have hi : s.a / b^3 ≤ q.a / b^3 + 16*D := by
    rw [← Nat.add_mul_div_left q.a (16*D) (pow_pos hb 3)]
    apply Nat.div_le_div_right
    unfold radiusCost at diff
    rw [show b^3*(16*D) = 8*(b^3*D)+8*(b^3*D) by ring]
    omega
  intro e
  have dvd := (Nat.modEq_iff_dvd' (show q.a/b^3 ≤ s.a/b^3 by omega)).mp
    (show q.a/b^3 ≡ s.a/b^3 [MOD multiplicity D] from e)
  have := Nat.le_of_dvd (by omega) dvd
  unfold multiplicity at this
  omega

/-- Lemma 20. The volume of any subcollection loses at most a factor
16D+1 on passing to the union, including arbitrary prefixes and suffixes. -/
theorem lemma_twenty [DecidableEq V] (hb : 0 < b) {S : Finset (Piece V)} (sub : S ⊆ t.Q) :
    I.massOf S ≤ (S.biUnion I.area).card * multiplicity D := by
  classical
  let U := S.biUnion I.area
  let A := S.sigma I.area
  have h : A.card ≤ (U ×ˢ range (multiplicity D)).card := by
    apply card_le_card_of_injOn (fun z => (z.snd,z.fst.a / b^3 % multiplicity D))
    · intro z hz
      obtain ⟨hq,hu⟩ := mem_sigma.mp hz
      exact mem_product.mpr ⟨mem_biUnion.mpr ⟨_,hq,hu⟩,mem_range.mpr
        (Nat.mod_lt _ (by unfold multiplicity; omega))⟩
    · rintro ⟨q,u⟩ hq ⟨s,v⟩ hs eq
      obtain ⟨mq,vu⟩ := mem_sigma.mp hq
      obtain ⟨ms,vv⟩ := mem_sigma.mp hs
      simp only [Prod.mk.injEq] at eq
      obtain ⟨rfl,e⟩ := eq
      have same : q = s := by
        by_contra ne
        rcases t.ord _ (sub mq) _ (sub ms) ne with le|le
        · exact t.slot_ne hb (sub mq) (sub ms) le vu vv e
        exact t.slot_ne hb (sub ms) (sub mq) le vv vu e.symm
      subst s
      rfl
  rw [card_product,card_range] at h
  unfold A at h
  rw [card_sigma] at h
  exact h

theorem cheap_interval (_hb : 0 < b) (he : 0 < Z) (i j : ℕ) (ij : i ≤ j) (jn : j ≤ n)
    (l : t.Cut i) (r : t.Cut j) (small : I.massOf (t.interval i j) ≤ quota b Z D) :
    H.edist (t.w.atV i) (t.w.atV j) ≤ ↑(j-i + 8*F*b^3*multiplicity D : ℕ) := by
  have er : (∑ q ∈ t.interval i j, I.err q.center) ≤ 8*F*b^3*multiplicity D := by
    apply Nat.le_of_mul_le_mul_right _ he
    rw [sum_mul]
    calc
      _ ≤ ∑ q ∈ t.interval i j, 8*F*(I.area q).card :=
        sum_le_sum fun q hq => I.scaled _ (t.legal q (mem_filter.mp hq).1).selected
      _ = 8*F*I.massOf (t.interval i j) := by rw [Initial.massOf,mul_sum]
      _ ≤ 8*F*quota b Z D := Nat.mul_le_mul_left _ small
      _ = _ := by unfold quota; ring
  exact (t.walk_cost i j ij jn l r).trans (ENat.natCast_le_natCast.mpr (Nat.add_le_add_left er _))

end Track
end Better.Balls
