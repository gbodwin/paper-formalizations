import Oracle.Rates
namespace Oracle
open SimpleGraph Finset Classical
noncomputable section
variable {V : Type} {G H : SimpleGraph V} {X : Finset V} {r : V} {D k l : ℕ}
  {P Q : SimpleGraph V → Prop}

/-- A candidate G determines a test. It always accepts G. Every graph that
passes satisfies P. No degree bound on that graph is available to the test. -/
def Cert (G : SimpleGraph V) (P : SimpleGraph V → Prop) (k : ℕ) :=
  ∃ f : SimpleGraph V → Prop, Learns (fun _ => True) f k ∧ f G ∧ ∀ H, f H → P H

theorem Cert.weaken (a : Cert G P k) (b : k ≤ l) : Cert G P l := by
  obtain ⟨f,t,y,h⟩ := a
  exact ⟨f,t.weaken b,y,h⟩

theorem Cert.imp (a : Cert G P k) (b : ∀ H, P H → Q H) : Cert G Q k := by
  obtain ⟨f,t,y,h⟩ := a
  exact ⟨f,t,y,fun H e => b H (h H e)⟩

theorem Cert.both (a : Cert G P k) (b : Cert G Q l) :
    Cert G (fun H => P H ∧ Q H) (l+k) := by
  obtain ⟨f,t,y,h⟩ := a
  obtain ⟨g,u,z,j⟩ := b
  refine ⟨fun H => f H ∧ g H,t.next ?_,⟨y,z⟩,fun H e => ⟨h H e.1,j H e.2⟩⟩
  intro J _
  apply (u.restrict (fun _ _ => trivial)).post
  intro A a B b e
  rw [a.2,b.2,e]

theorem Cert.matching {A : Type} {f : SimpleGraph V → A}
    (t : Learns (fun _ => True) f k) :
    Cert G (fun H => f H = f G) k := by
  refine ⟨_,t.post (g := fun H => f H = f G) ?_,rfl,fun _ h => h⟩
  intro A _ B _ e
  rw [e]

theorem Cert.finishTest (c : Cert G (fun H => P H → Q H) k)
    (t : Learns (fun H => P H ∧ Q H) id l) :
    Learns P (fun H => H = G) (l+k) := by
  obtain ⟨f,u,y,h⟩ := c
  apply (u.restrict (fun _ _ => trivial)).next
  intro J _
  by_cases e : f J
  · apply (t.restrict (Q := fun H => P H ∧ f H = f J) (fun H a => ⟨a.1,h H (a.2.symm ▸ e) a.1⟩)).post
    intro A _ B _ eq
    exact congrArg (fun K => K = G) eq.symm
  · apply free False
    intro H a
    apply propext
    exact ⟨False.elim,fun eq => e (a.2 ▸ eq.symm ▸ y)⟩

/-- Choose cuts in the candidate offline. Test each exact descendant set
and each small leaf's ancestry matrix. A match forces a common spanning tree. -/
theorem tree_cert_aux (S : Star G r X) (bd : Bound G D) (hd : 0 < D)
    (fuel : rank (8*D) (mass X) ≤ k) :
    ∃ T, Spanning G r X T ∧
      Cert G (fun H => Star H r X → Spanning H r X T) (mass X * (16*D) * (k+1)) := by
  induction k using Nat.strong_induction_on generalizing r X with
  | h k ih =>
    by_cases sm : X.card ≤ 1
    · have tr (H : SimpleGraph V) (R : Star H r X) :
          Spanning H r X (fun _ _ => False) :=
        ⟨R.root,fun h => h.elim,fun a n => (n (card_le_one_iff.mp sm a R.root)).elim⟩
      exact ⟨_,tr G S,fun _ => True,free True (fun _ _ => rfl),trivial,fun H _ => tr H⟩
    have size : X.card ≤ 2*mass X := by unfold mass; omega
    by_cases big : 8*D < X.card
    case neg =>
      obtain ⟨T,t⟩ := build S
      have q := allPairs (P := fun _ => True) (k := 1)
        (fun H (u v : ↥X) => Bet H r u v) (fun _ _ => one _ _ _)
      rw [Fintype.card_coe,mul_one] at q
      refine ⟨T,t,((Cert.matching (G := G) q).imp ?_).weaken ?_⟩
      · intro H e R
        exact Same.move ⟨S,R,fun u hu v hv =>
          iff_of_eq (congrFun (congrFun e ⟨u,hu⟩) ⟨v,hv⟩).symm⟩ t
      · apply le_trans _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos k))
        nlinarith [Nat.mul_le_mul size (show X.card ≤ 8*D by omega)]
    obtain ⟨s,hs,lo,hi⟩ := lemma13 S bd hd
    have cut : Split G D r X s := ⟨hs,by nlinarith,by omega⟩
    obtain ⟨m,l,b⟩ := cut_sizes S hd big cut
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    obtain ⟨U,u,c⟩ := ih j (by omega) (claim17 S hs) (by omega)
    obtain ⟨T,t,d⟩ := ih j (by omega) (claim19 S hs) (by omega)
    have q : Learns (fun _ => True) (fun H => desc H r X s) X.card := by
      have test := batch (P := fun _ => True) (k := 1) X (fun H v => Bet H r s v)
        (fun _ _ => one _ _ _)
      rw [mul_one] at test
      apply test.post
      intro A _ B _ e
      apply filter_congr
      intro v hv
      exact iff_of_eq (congrFun e ⟨v,hv⟩).symm
    refine ⟨_,claim20 S hs t u,(((Cert.matching (G := G) q).both (c.both d)).imp ?_).weaken ?_⟩
    · rintro H ⟨eq,w,z⟩ R
      unfold rest at z
      rw [← eq] at w z
      exact claim20 R hs (z (claim19 R hs)) (w (claim17 R hs))
    · rw [← Nat.add_mul,← Nat.add_mul,add_comm (mass (rest G r X s)),m]
      nlinarith

theorem tree_cert (i : ℕ) (S : Star G r X) (bd : Bound G D) (hd : 0 < D) :
    ∃ T, Spanning G r X T ∧
      Cert G (fun H => Star H r X → Spanning H r X T) (cost16 i D X.card) := by
  obtain ⟨T,t,c⟩ := tree_cert_aux S bd hd (k := depth D X.card)
    ((rank_upper (by omega : 0 < 8*D)).le.trans (Nat.mul_le_mul_left _
      (Nat.add_le_add_right (Nat.log_mono_right (Nat.sub_le _ 1)) _)))
  exact ⟨T,t,c.weaken (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.le_add_left _ _)))⟩

end
end Oracle
