import PrintedInit
namespace Better.Balls.Track
open Finset
variable {V : Type*} [Fintype V] {G H : SimpleGraph V} {a b D E K F Q Z : ℕ}
    {I : Initial G H a b D E K F Q Z} {x y : V} {n : ℕ}
    {P : Ledger V} (t : Track I x y n) {q s : Piece V}

def rankAt (rev : Bool) (k : ℕ) (p : Piece V) := if rev then k-p.b else p.a

def beforeAt (rev : Bool) (p : Piece V) :=
  t.Q.filter (fun u => rankAt rev n u < rankAt rev n p)

noncomputable def endSet (rev : Bool) :=
  t.Q.filter (fun p => I.massOf (t.beforeAt rev p) < b^3*Z)

theorem before_left (hq : q ∈ t.Q) : t.beforeAt false q = t.prior q := by
  ext s
  simp only [beforeAt,rankAt,Bool.false_eq_true,ite_false,prior,interval,mem_filter]
  by_cases hs : s ∈ t.Q
  · simp only [hs,true_and]
    have hn := (t.legal s hs).nonempty
    have h := (t.legal q hq).nonempty
    by_cases eq : s = q
    · subst s;omega
    have := t.ord s hs q hq eq
    omega
  simp [hs]

theorem before_right (hq : q ∈ t.Q) : t.beforeAt true q = t.later q := by
  ext s
  simp only [beforeAt,rankAt,ite_true,later,interval,mem_filter]
  by_cases hs : s ∈ t.Q
  · simp only [hs,true_and]
    have sn := (t.legal s hs).nonempty
    have sb := (t.legal s hs).bound
    have qn := (t.legal q hq).nonempty
    have qb := (t.legal q hq).bound
    by_cases eq : s = q
    · subst s;omega
    have := t.ord s hs q hq eq
    omega
  simp [hs]

theorem end_down (rev : Bool) (hs : s ∈ t.Q) (hq : q ∈ t.endSet rev)
    (lt : rankAt rev n s < rankAt rev n q) : s ∈ t.endSet rev := by
  refine mem_filter.mpr ⟨hs,lt_of_le_of_lt (I.mass_mono ?_) (mem_filter.mp hq).2⟩
  intro r hr
  exact mem_filter.mpr ⟨(mem_filter.mp hr).1,lt_trans (mem_filter.mp hr).2 lt⟩

/-- Inclusion-minimal initial or terminal segment, including its crossing piece. -/
theorem end_minimal (rev : Bool) {S : Finset (Piece V)}
    (sub : S ⊆ t.Q) (mass : b^3*Z ≤ I.massOf S)
    (down : ∀ q ∈ S, ∀ s ∈ t.Q, rankAt rev n s < rankAt rev n q → s ∈ S) :
    t.endSet rev ⊆ S := by
  intro q h
  obtain ⟨hq,low⟩ := mem_filter.mp h
  by_contra miss
  apply (not_lt_of_ge (mass.trans (I.mass_mono (T := t.beforeAt rev q) ?_))) low
  intro s hs
  have sn := (t.legal s (sub hs)).nonempty
  have sb := (t.legal s (sub hs)).bound
  have qn := (t.legal q hq).nonempty
  have qb := (t.legal q hq).bound
  have ord := t.ord s (sub hs) q hq (by rintro rfl; contradiction)
  have nope := mt (down s hs q hq) miss
  exact mem_filter.mpr ⟨sub hs,by cases rev <;> simp [rankAt] at nope ⊢ <;> omega⟩

theorem end_mass (rev : Bool) (full : b^3*Z ≤ I.massOf t.Q) :
    b^3*Z ≤ I.massOf (t.endSet rev) := by
  classical
  by_cases all : t.Q ⊆ t.endSet rev
  · exact full.trans (I.mass_mono all)
  obtain ⟨p,hp,hmin⟩ := exists_min_image (t.Q \ t.endSet rev) (rankAt rev n)
    (sdiff_nonempty.mpr all)
  obtain ⟨mem,miss⟩ := mem_sdiff.mp hp
  have hi : b^3*Z ≤ I.massOf (t.beforeAt rev p) :=
    le_of_not_gt (fun l => miss (mem_filter.mpr ⟨mem,l⟩))
  apply hi.trans
  apply I.mass_mono
  intro s hs
  obtain ⟨hs,lt⟩ := mem_filter.mp hs
  by_contra out
  exact not_lt_of_ge (hmin s (mem_sdiff.mpr ⟨hs,out⟩)) lt

theorem end_scale (b Z D : ℕ) : b^3*Z ≤ quota b Z D :=
  Nat.le_mul_of_pos_right _ (by unfold multiplicity;omega)

theorem purchased_mass (hb : 0 < b) (hz : 0 < Z)
    (fail : ¬Price G H P x y (n+allowance b D F)) :
    b^3*Z ≤ I.massOf t.Q := by
  by_contra! small
  have bound := t.cheap_interval hb hz 0 n (Nat.zero_le _) le_rfl t.at_zero t.at_end
    ((I.mass_mono (filter_subset _ _)).trans (small.le.trans (end_scale _ _ _)))
  rw [t.w.first,t.w.last,Nat.sub_zero] at bound
  exact fail ((Price.real bound).weaken (by unfold allowance reachCost;omega))

/-- Lemma 20 at the printed threshold, including the nonempty purchase check. -/
theorem printed_twenty [DecidableEq V] (rev : Bool) (hb : 0 < b) (hz : 0 < Z)
    (fail : ¬Price G H P x y (n+allowance b D F)) :
    b^3*Z ≤ ((t.endSet rev).biUnion I.area).card * multiplicity D :=
  (t.end_mass rev (t.purchased_mass hb hz fail)).trans
    (t.lemma_twenty hb (filter_subset _ _))

theorem end_low (rev : Bool) (hs : s ∈ t.endSet rev) :
    I.massOf (t.beforeAt rev s) < quota b Z D :=
  lt_of_lt_of_le (mem_filter.mp hs).2 (end_scale _ _ _)

/-- Lemma 21 for the union of the original end clusters. -/
theorem printed_twenty_one [DecidableEq V] (hb : 0 < b) (hz : 0 < Z)
    {u v : V} (hu : u ∈ (t.endSet false).biUnion I.area)
    (hv : v ∈ (t.endSet true).biUnion I.area) :
    let A : ℕ := 8*F*b^3*multiplicity D+2*radiusCost b D
    H.edist x u ≤ G.edist x u + A ∧ H.edist v y ≤ G.edist v y + A := by
  obtain ⟨p,hp,up⟩ := mem_biUnion.mp hu
  obtain ⟨s,hs,vs⟩ := mem_biUnion.mp hv
  have l := (mem_filter.mp hp).1
  have r := (mem_filter.mp hs).1
  have left := t.end_low false hp
  have right := t.end_low true hs
  rw [t.before_left l] at left
  rw [t.before_right r] at right
  exact ⟨(t.lemma_twenty_one hb hz l up).1 left,(t.lemma_twenty_one hb hz r vs).2 right⟩
end Better.Balls.Track
