import Better.Volume
namespace Better.Balls
open Finset
variable {V : Type*} [Fintype V] {G H : SimpleGraph V} {a b D E K F Q₀ Z : ℕ} {x y : V} {n : ℕ}
  {I : Initial G H a b D E K F Q₀ Z}

theorem Initial.mass_mono {S T : Finset (Piece V)} (I : Initial G H a b D E K F Q₀ Z)
    (sub : S ⊆ T) : I.massOf S ≤ I.massOf T :=
  sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)

namespace Track
variable (t : Track I x y n) {q s : Piece V}

noncomputable def prior (q : Piece V) := t.interval 0 q.a
noncomputable def later (q : Piece V) := t.interval q.b n
noncomputable def pre (q : Piece V) :=
  (t.prior q).filter (fun r => I.massOf (t.prior r) < quota b Z D)
noncomputable def suf (q : Piece V) :=
  (t.later q).filter (fun r => I.massOf (t.later r) < quota b Z D)

theorem enough_pre (q : Piece V) (big : quota b Z D ≤ I.massOf (t.prior q)) :
    quota b Z D ≤ I.massOf (t.pre q) := by
  classical
  by_cases all : t.prior q ⊆ t.pre q
  · exact big.trans (I.mass_mono all)
  obtain ⟨r,hr⟩ := sdiff_nonempty.mpr all
  obtain ⟨s,hs,small⟩ := exists_min_image (t.prior q \ t.pre q) Piece.a ⟨r,hr⟩
  obtain ⟨m,notPre⟩ := mem_sdiff.mp hs
  have high : quota b Z D ≤ I.massOf (t.prior s) :=
    le_of_not_gt (fun h => notPre (mem_filter.mpr ⟨m,h⟩))
  apply high.trans
  apply I.mass_mono
  intro u hu
  obtain ⟨mu,_,ub⟩ := mem_filter.mp hu
  obtain ⟨ms,_,sb⟩ := mem_filter.mp m
  have un := (t.legal u mu).nonempty
  have sn := (t.legal s ms).nonempty
  have inP : u ∈ t.prior q := mem_filter.mpr ⟨mu,Nat.zero_le _,by omega⟩
  by_contra out
  have := small u (mem_sdiff.mpr ⟨inP,out⟩)
  omega

theorem enough_suf (q : Piece V) (big : quota b Z D ≤ I.massOf (t.later q)) :
    quota b Z D ≤ I.massOf (t.suf q) := by
  classical
  by_cases all : t.later q ⊆ t.suf q
  · exact big.trans (I.mass_mono all)
  obtain ⟨r,hr⟩ := sdiff_nonempty.mpr all
  obtain ⟨s,hs,large⟩ := exists_max_image (t.later q \ t.suf q) Piece.b ⟨r,hr⟩
  obtain ⟨m,notSuf⟩ := mem_sdiff.mp hs
  have high : quota b Z D ≤ I.massOf (t.later s) :=
    le_of_not_gt (fun h => notSuf (mem_filter.mpr ⟨m,h⟩))
  apply high.trans
  apply I.mass_mono
  intro u hu
  obtain ⟨mu,ub,un⟩ := mem_filter.mp hu
  obtain ⟨ms,sb,_⟩ := mem_filter.mp m
  have uu := (t.legal u mu).nonempty
  have sn := (t.legal s ms).nonempty
  have inP : u ∈ t.later q := mem_filter.mpr ⟨mu,by omega,un⟩
  by_contra out
  have := large u (mem_sdiff.mpr ⟨inP,out⟩)
  omega

theorem approach (pos : 0 < b) (he : 0 < Z) (hq : q ∈ t.Q)
    (h : I.massOf (t.prior q) < quota b Z D) :
    H.edist x (t.w.atV q.a) ≤ ↑(q.a + 8*F*b^3*multiplicity D : ℕ) := by
  have m := t.legal q hq
  have est := t.cheap_interval pos he 0 q.a (Nat.zero_le _) (m.nonempty.le.trans m.bound)
    t.at_zero (t.at_left hq) h.le
  rwa [t.w.first,Nat.sub_zero] at est

theorem depart (pos : 0 < b) (he : 0 < Z) (hq : q ∈ t.Q)
    (h : I.massOf (t.later q) < quota b Z D) :
    H.edist (t.w.atV q.b) y ≤ ↑(n-q.b + 8*F*b^3*multiplicity D : ℕ) := by
  have est := t.cheap_interval pos he q.b n (t.legal q hq).bound le_rfl
    (t.at_right hq) t.at_end h.le
  rwa [t.w.last] at est

omit [Fintype V] in
theorem off_path {u v z : V} {p e L : ℕ} (sub : H ≤ G) (eq : G.edist u v = p)
    (base : H.edist u v ≤ ↑(p+e)) (side : H.edist v z ≤ L) :
    H.edist u z ≤ G.edist u z + ↑(e+2*L : ℕ) := by
  have d := combine base side (le_refl _)
  have s := (SimpleGraph.edist_anti sub).trans side
  rw [SimpleGraph.edist_comm] at s
  have w := (G.edist_triangle (u := u) (v := z) (w := v)).trans (add_le_add le_rfl s)
  rw [eq] at w
  rw [Nat.cast_add,Nat.cast_add] at d
  apply d.trans
  apply (add_le_add (add_le_add w (le_refl _)) (le_refl _)).trans
  push_cast
  exact le_of_eq (by ring)

theorem lemma_twenty_one (pos : 0 < b) (he : 0 < Z) (hq : q ∈ t.Q)
    {z : V} (hz : z ∈ I.area q) :
    (I.massOf (t.prior q) < quota b Z D →
      H.edist x z ≤ G.edist x z + ↑(8*F*b^3*multiplicity D+2*radiusCost b D : ℕ)) ∧
    (I.massOf (t.later q) < quota b Z D →
      H.edist z y ≤ G.edist z y + ↑(8*F*b^3*multiplicity D+2*radiusCost b D : ℕ)) := by
  have m := t.legal q hq
  constructor
  · intro h
    have d := segment_distance t.dist t.w (Nat.zero_le q.a) (m.nonempty.le.trans m.bound)
    rw [t.w.first,Nat.sub_zero] at d
    exact off_path I.sub d (t.approach pos he hq h) (t.near_start hq hz)
  intro h
  have d := segment_distance t.dist t.w m.bound le_rfl
  rw [t.w.last,SimpleGraph.edist_comm] at d
  have cost := t.depart pos he hq h
  rw [SimpleGraph.edist_comm] at cost
  rw [SimpleGraph.edist_comm,SimpleGraph.edist_comm (G := G)]
  exact off_path I.sub d cost (I.cheapC _ m.selected _ (t.end_in hq) _ hz)
end Track
end Better.Balls
