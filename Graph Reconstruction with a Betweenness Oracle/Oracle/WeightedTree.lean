import Oracle.WeightedSample
import Oracle.LocalRates

namespace Oracle.Weighted
open SimpleGraph Finset Classical
noncomputable section
variable {V : Type} {G H : Net V} {X : Finset V} {r v s : V} {D : ℕ}


structure Same (G H : Net V) (r : V) (X : Finset V) : Prop where
  left : Star G r X
  right : Star H r X
  anc : ∀ a ∈ X, ∀ v ∈ X, Bet G r a v ↔ Bet H r a v

theorem Same.move (w : Same G H r X) {T : V → V → Prop} (t : Spanning G r X T) :
    Spanning H r X T where
  root := t.root
  total := t.total
  arc := by
    intro a b h
    obtain ⟨ha,hb,ne,p,f⟩ := t.arc h
    have g := (w.anc a ha b hb).mp p
    refine ⟨ha,hb,ne,g,fun z y => ?_⟩
    obtain ⟨l,u⟩ := g.insert y
    have hz := w.right.closed hb l
    exact f z (((w.anc a ha z hz).mpr u).join ((w.anc z hz b hb).mpr l)).2

theorem build (S : Star G r X) : ∃ T, Spanning G r X T := by
  have pick (v) (hv : v ∈ X ∧ v ≠ r) := S.parent hv.1 hv.2
  refine ⟨fun a b => ∃ h : b ∈ X ∧ b ≠ r, a = (pick b h).choose,S.root,?_,?_⟩
  · rintro a b ⟨h,rfl⟩
    exact ⟨(pick b h).choose_spec.1,h.1,(pick b h).choose_spec.2⟩
  · intro b hb n
    exact ⟨_,⟨⟨hb,n⟩,rfl⟩,fun a ⟨_,e⟩ => e⟩

theorem base (X : Finset V) (r : V) :
    Solves (fun G => Star G r X) (fun G => Spanning G r X) (X.card^2) 0 := by
  have q := allPairs (P := fun G => Star G r X) (k := 1)
    (fun G (u v : ↥X) => Bet G r u v) (fun u v => one r u v)
  rw [Fintype.card_coe,mul_one] at q
  let f (G : Net V) := if h : Star G r X then (build h).choose else fun _ _ => False
  -- Choose a consistent model for each transcript, without reading the hidden graph.
  let P (a : ↥X → ↥X → Prop) (G : Net V) :=
    Star G r X ∧ (fun u v : ↥X => Bet G r u v) = a
  let out (a : ↥X → ↥X → Prop) := if h : ∃ G, P a G then f h.choose else fun _ _ => False
  apply (q.solve (R := fun G a => P a G) (fun G p => ⟨p,rfl⟩)).post out
  intro H h a p
  have e : ∃ G, P a G := ⟨H,p⟩
  obtain ⟨S,z⟩ := e.choose_spec
  have w : Same e.choose H r X := ⟨S,h,fun u hu v hv =>
    iff_of_eq (congrFun (congrFun (z.trans p.2.symm) ⟨u,hu⟩) ⟨v,hv⟩)⟩
  simpa only [out,dite_eq_left e,f,dite_eq_left S] using w.move (build S).choose_spec

theorem cut_sizes (S : Star G r X) (hd : 0 < D) (big : 8*D < X.card)
    (c : Split G D r X s) :
    let L := desc G r X s
    let R := rest G r X s
    mass L + mass R = mass X ∧
    rank (8*D) (mass L) < rank (8*D) (mass X) ∧
    rank (8*D) (mass R) < rank (8*D) (mass X) := by
  intro L R
  obtain ⟨hs,l,u⟩ := c
  have ls : L ⊆ X := filter_subset _ _
  have lc := card_le_card ls
  have sm : s ∈ L := (claim17 S hs).root
  have rc : R.card = X.card-L.card+1 := by
    rw [show R = insert s (X \ L) by rfl,card_insert_of_notMem (by simp [sm]),card_sdiff_of_subset ls]
  change X.card ≤ 4*D*L.card at l
  change 2*L.card ≤ X.card+1 at u
  have ln : 2 ≤ L.card := by nlinarith
  unfold mass
  have eq : L.card - 1 + (R.card - 1) = X.card - 1 := by omega
  have fact := congrArg (fun n => 8*D*n) eq
  rw [Nat.mul_add] at fact
  have costL : X.card - 1 ≤ 8*D*(L.card - 1) := by
    have z : L.card - 1 + 1 = L.card := by omega
    apply (Nat.sub_le X.card 1).trans
    apply l.trans
    rw [show 8*D*(L.card-1) = 4*D*(2*(L.card-1)) by ring]
    exact Nat.mul_le_mul_left _ (by omega)
  have costR : X.card - 1 ≤ 8*D*(R.card - 1) := by
    have : X.card - 1 ≤ 2*(R.card - 1) := by omega
    nlinarith
  exact ⟨eq,dropRank (by omega) (by omega) (by omega) (by omega),
    dropRank (by omega) (by omega) (by omega) (by omega)⟩


theorem span_aux (hd : 0 < D) (i k : ℕ) (r : V) (X : Finset V)
    (fuel : rank (8*D) (mass X) ≤ k) :
    Solves (fun G => Star G r X ∧ Bound G D) (fun G => Spanning G r X)
      (work i D k (mass X)) (risk i k (mass X)) := by
  let _ : Nonempty V := ⟨r⟩
  induction k using Nat.strong_induction_on generalizing X r with
  | h k ih =>
    have re := err_pos i
    have rp (k m) : 0 ≤ risk i k m := by unfold risk; positivity
    by_cases small : X.card ≤ 1
    · refine ⟨.ret (fun _ _ => False),fun G p => ?_⟩
      have sp : Spanning G r X (fun _ _ => False) := ⟨p.1.root,fun h => h.elim,
        fun h ne => (ne (card_le_one_iff.mp small h p.1.root)).elim⟩
      rw [Program.E,bit,ite_eq_right (not_not.mpr sp)]
      exact rp _ _
    have size : X.card ≤ 2*mass X := by unfold mass; omega
    by_cases big : 8*D < X.card
    case neg =>
      apply ((base X r).restrict (fun _ p => p.1)).weaken _ (rp _ _)
      unfold work unitCost
      calc
        X.card^2 = X.card * X.card := sq _
        _ ≤ (2*mass X)*(8*D) := Nat.mul_le_mul size (by omega)
        _ ≤ mass X * (2*(1+price i D)+16*D) := by nlinarith
        _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)
    have pk : 0 < k := by
      have m : mass X ≠ 0 := by unfold mass; omega
      have : 8*D ≤ 8*D * mass X / 2 ^ Nat.log 2 (mass X) :=
        (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr
          (Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ m))
      unfold rank at fuel; omega
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pk.ne'
    apply Solves.weaken (k := work i D j (mass X) + (X.card + X.card * price i D))
      (e := risk i j (mass X) + X.card * err i)
    · apply (cut X r hd i).next (rp _ _)
      rintro ⟨s,L⟩ ⟨G,p,c⟩
      have eq : L = desc G r X s := c.2
      let R := insert s (X \ L)
      have sizes : mass L + mass R = mass X ∧ rank (8*D) (mass L) < rank (8*D) (mass X) ∧
          rank (8*D) (mass R) < rank (8*D) (mass X) := by
        unfold R; rw [eq]; exact cut_sizes p.1 hd big c.1
      obtain ⟨m,dl,dr⟩ := sizes
      have left := ih j (by omega) s L (by omega)
      have right := ih j (by omega) r R (by omega)
      have l {H : Net V} (h : (Star H r X ∧ Bound H D) ∧ Cut H D r X (s,L)) :
          Star H s L ∧ Bound H D := by
        rw [show L = desc H r X s from h.2.2]; exact ⟨claim17 h.1.1 h.2.1.1,h.1.2⟩
      have b {H : Net V} (h : (Star H r X ∧ Bound H D) ∧ Cut H D r X (s,L)) :
          Star H r R ∧ Bound H D := by
        unfold R; rw [show L = desc H r X s from h.2.2]; exact ⟨claim19 h.1.1 h.2.1.1,h.1.2⟩
      rw [show work i D j (mass X) = work i D j (mass R) + work i D j (mass L) by
            unfold work; rw [← m]; ring,
          show risk i j (mass X) = risk i j (mass R) + risk i j (mass L) by
            unfold risk; rw [← m,Nat.cast_add]; ring]
      apply (left.restrict (fun _ h => l h)).combine (right.restrict (fun _ h => b h)) (rp _ _)
        (fun U T a b => T a b ∨ U a b)
      intro H h U T u t
      have z : L = desc H r X s := h.2.2
      unfold R at t; rw [z] at t u
      exact claim20 h.1.1 h.2.1.1 t u
    · unfold work unitCost
      rw [Nat.succ_eq_add_one,Nat.add_assoc]
      nlinarith [Nat.mul_le_mul_right (price i D) size]
    · unfold risk
      push_cast
      have t : (X.card:ℚ) ≤ 2*mass X := by exact_mod_cast size
      nlinarith

theorem lemma16 (hd : 0 < D) (i : ℕ) (r : V) (X : Finset V) :
    Solves (fun G => Star G r X ∧ Bound G D) (fun G => Spanning G r X)
      (work i D (depth D X.card) (mass X)) (risk i (depth D X.card) (mass X)) := by
  apply span_aux hd
  exact (rank_upper (by omega : 0 < 8*D)).le.trans (Nat.mul_le_mul_left _
    (Nat.add_le_add_right (Nat.log_mono_right (Nat.sub_le _ 1)) _))

/-- The logarithm depends on the local size even for an ambient degree cap
larger than the number of vertices to be learned. -/
theorem weighted16 (r : V) (X : Finset V) (hd : 0 < D) (c : ℕ) :
    let m := X.card
    Solves (fun G => Star G r X ∧ Bound G D) (fun G => Spanning G r X)
      (300000*m*D^2*(budget m c)^3) (1/((m:ℚ)+1)^c) := by
  intro m
  by_cases d : D ≤ m+1
  · exact (lemma16 hd (boost (budget m c)) r X).weaken
      (cost_small hd (budget_large m c)) (high28 d c)
  · apply ((base X r).restrict (fun _ h => h.1)).weaken _ (by positivity)
    exact (show X.card^2 ≤ 3*m^2 by unfold m; omega).trans (small_work (by omega) _)


end
end Oracle.Weighted
