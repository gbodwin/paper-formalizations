import Better.History
import Better.SmallDemand
namespace Better.Balls
open Finset
variable {V : Type*} [Fintype V] {G H J : SimpleGraph V} {a b D E K F Q₀ Z : ℕ}
  {I : Initial G H a b D E K F Q₀ Z} {x y : V} {n : ℕ} {P : Ledger V}

/-- The splice in Reroute also preserves inclusion of missing positions for a larger graph. -/
theorem tie_clear (inc : H ≤ J) (sub : H ≤ G) (h : G.edist x y = n) (w : Walk (arcs G) x y n)
    (opt : ∀ v : Walk (arcs G) x y n, missing J v ⊆ missing J w →
      (missing H w).card ≤ (missing H v).card)
    {a b : ℕ} (ab : a ≤ b) (bn : b ≤ n)
    (short : H.edist (w.atV a) (w.atV b) ≤ ↑(b-a))
    {i : ℕ} (ai : a ≤ i) (ib : i < b) : H.Adj (w.atV i) (w.atV (i+1)) := by
  classical
  have ge := SimpleGraph.edist_anti (u := w.atV a) (v := w.atV b) sub
  rw [segment_distance h w ab bn] at ge
  obtain ⟨u⟩ := walk_of_edist (le_antisymm short ge)
  let f := fun k => if a ≤ k ∧ k ≤ b then u.atV (k-a) else w.atV k
  have fa : f a = w.atV a := by simp [f,ab,u.first]
  have fb : f b = w.atV b := by simp [f,ab,u.last]
  have inside (k) (ha : a ≤ k) (hb : k < b) : H.Adj (f k) (f (k+1)) := by
    simp only [f,ite_eq_left (show a ≤ k ∧ k ≤ b by omega),
      ite_eq_left (show a ≤ k+1 ∧ k+1 ≤ b by omega)]
    rw [show k+1-a = k-a+1 by omega]
    exact mem_arcs.mp (u.step _ (by omega))
  have outside (k) (hk : k < n) (nc : ¬(a ≤ k ∧ k < b)) :
      f k = w.atV k ∧ f (k+1) = w.atV (k+1) := by
    have o (j : ℕ) (hj : j ≤ a ∨ b ≤ j) : f j = w.atV j := by
      by_cases l : j = a
      · exact l.symm ▸ fa
      by_cases r : j = b
      · exact r.symm ▸ fb
      exact ite_eq_right (by omega : ¬ (a ≤ j ∧ j ≤ b))
    exact ⟨o _ (by omega),o _ (by omega)⟩
  have f0 : f 0 = x := by
    by_cases z : a = 0
    · exact (show f 0 = w.atV 0 by simpa only [z] using fa).trans w.first
    exact (ite_eq_right (show ¬ (a ≤ 0 ∧ 0 ≤ b) by omega)).trans w.first
  have fn : f n = y := by
    by_cases z : b = n
    · exact (show f n = w.atV n by simpa only [z] using fb).trans w.last
    exact (ite_eq_right (show ¬ (a ≤ n ∧ n ≤ b) by omega)).trans w.last
  have step (k) (hk : k < n) : (f k,f (k+1)) ∈ arcs G := by
    by_cases c : a ≤ k ∧ k < b
    · exact mem_arcs.mpr (sub (inside k c.1 c.2))
    obtain ⟨l,r⟩ := outside k hk c
    rw [l,r]
    exact w.step _ hk
  let v : Walk (arcs G) x y n := ⟨f,f0,fn,step⟩
  have ss : missing H v ⊆ missing H w := by
    intro k hk
    obtain ⟨lt,nh⟩ := mem_missing.mp hk
    have c : ¬(a ≤ k ∧ k < b) := fun z => nh (inside k z.1 z.2)
    obtain ⟨l,r⟩ := outside k lt c
    exact mem_missing.mpr ⟨lt,by rw [← l,← r]; exact nh⟩
  have keep : missing J v ⊆ missing J w := by
    intro k hk
    obtain ⟨lt,nh⟩ := mem_missing.mp hk
    have c : ¬(a ≤ k ∧ k < b) := fun z => nh (inc (inside k z.1 z.2))
    obtain ⟨l,r⟩ := outside k lt c
    exact mem_missing.mpr ⟨lt,by rw [← l,← r]; exact nh⟩
  by_contra bad
  have proper : missing H v ⊂ missing H w :=
    (ssubset_iff_of_subset ss).mpr ⟨i,mem_missing.mpr ⟨by omega,bad⟩,
      fun hi => (mem_missing.mp hi).2 (inside i ai ib)⟩
  exact (card_lt_card proper).not_ge (opt v keep)

/-- First minimize missing edges in the auxiliary union. Among ties,
minimize missing edges in H. The genuine test is still in the ledger. -/
theorem tie_track (I : Initial G H a b D E K F Q₀ Z) (hb : 0 < b) (inc : H ≤ J)
    (fx : Free G I.B x) (fy : Free G I.B y) (d : G.edist x y = n) :
    ∃ t : Track I x y n, t.Avoid ∧ ∀ v : Walk (arcs G) x y n,
      (missing J t.w).card ≤ (missing J v).card := by
  classical
  let Best := fun w : Walk (arcs G) x y n => ∀ v : Walk (arcs G) x y n,
    (missing J w).card ≤ (missing J v).card
  obtain ⟨u,hu⟩ := least_missing J d
  have ex : ∃ k, ∃ w : Walk (arcs G) x y n, Best w ∧ (missing H w).card = k := ⟨_,u,hu,rfl⟩
  obtain ⟨w,hw,hk⟩ := Nat.find_spec ex
  have tie (v : Walk (arcs G) x y n) (m : missing J v ⊆ missing J w) :
      (missing H w).card ≤ (missing H v).card :=
    hk.le.trans (Nat.find_min' ex ⟨v,fun z => (card_le_card m).trans (hw z),rfl⟩)
  have av : ∀ i < n, ∀ c r, (c,r) ∈ I.B → w.atV i ∈ ball G c r →
      w.atV (i+1) ∈ ball G c r → H.Adj (w.atV i) (w.atV (i+1)) := by
    intro i hi c r hc l j
    obtain ⟨s,t,si,it,tn,inside,prev,next⟩ :=
      excursion (A := fun k => w.atV k ∈ ball G c r) hi l j
    have st : s ≤ t := by omega
    have aa := inside s le_rfl st
    have bb := inside t st le_rfl
    have la := (endpoint_or_layer w (st.trans tn) aa prev).resolve_right (fun e => fx c r hc e.2)
    have lb := (last_or_layer w tn bb next).resolve_right (fun e => fy c r hc e.2)
    have il := induced_length (w.portion s t st tn) (ball G c r)
      (fun k h => inside (s+k) (by omega) (by omega)) aa bb
    exact tie_clear inc I.sub d w tie st tn
      ((I.guardB c r hc ⟨_,aa⟩ ⟨_,bb⟩ la lb).trans il) si it
  obtain ⟨Q,legal,ord,cover,_,inj⟩ :=
    lemma_eighteen d w av (fun v hv => (pow_pos hb 3).trans_le (I.radius v hv).1) I.cover
  exact ⟨⟨w,Q,d,fun q hq => (legal q hq).1,fun q hq => (legal q hq).2,ord,cover,inj⟩,av,hw⟩
end Better.Balls
