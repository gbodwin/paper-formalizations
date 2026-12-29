import LocalError.Along

namespace LocalError.Network
open SimpleGraph Finset
variable {V : Type} [DecidableEq V] {N : Network V} {s i j t : V}
    {H K : Finset (Sym2 V)} {W ε : ℝ}
variable [Fintype V] {L d m : ℕ}

theorem chargeTwo (l : N.G.Walk s i) (p : N.G.Walk i j) (r : N.G.Walk j t)
    (hs : N.Short (l.append (p.append r)))
    (hl : Uses H l) (hp : Uses K p) (hr : Uses H r) (inc : H ⊆ K)
    (D : N.Light d H) (hw : ∀ e ∈ p.edges, N.w e ≤ W)
    (A B : Finset V) (hA : (m+1) ≤ A.card) (hB : (m+1) ≤ B.card)
    (ha : ∀ a ∈ A, N.Along l a) (hb : ∀ b ∈ B, N.Along r b)
    (he : 0 ≤ ε) (hw0 : 0 ≤ W) (hL : 8 ≤ L*ε)
    (bad : ¬N.Route H s t (N.cost (l.append (p.append r)) + (2+ε)*W)) :
    72*N.score H L ε W + (d*(m+1))*missing H p ≤ 72*N.score K L ε W := by
  obtain ⟨X,hX,hx⟩ := attached_count D p (Short.left p r (Short.right l _ hs)) hw
  have hg : N.score H L ε W + X.card*min A.card B.card ≤ N.score K L ε W := by
    apply score_gain inc he hw0 hL
    intro x h
    have both (a) (h1 : a ∈ A) (b) (h2 : b ∈ B) :=
      alongTriple l p r hs hl hp hr inc (ha a h1) (hx x h) (hb b h2) bad
    have better {a : V} (h : N.Close K a x (2*W)) : N.Close K a x (4*W) :=
      fun w => (h w).weaken (by linarith)
    by_cases hm : ∀ a ∈ A, N.Close K a x (4*W) ∧ N.Drop H K a x (ε*W/2)
    · exact ⟨A,min_le_left _ _,hm⟩
    obtain ⟨a,h1,h2⟩ := by
      push Not at hm
      exact hm
    refine ⟨B,min_le_right _ _,?_⟩
    intro b hb'
    obtain ⟨h3,h4,h5⟩ := both a h1 b hb'
    exact ⟨better h4,h5.resolve_left (h2 (better h3))⟩
  have hu : (m+1) ≤ 12 * min A.card B.card := by omega
  have h1 := Nat.mul_le_mul hX hu
  rw [show d*missing H p*((m+1)) = (d*(m+1))*missing H p by ring,
      show 6*X.card*(12*min A.card B.card) = 72*(X.card*min A.card B.card) by ring] at h1
  omega

variable {R : ℕ}
theorem endWalk (L : N.Light d H) (p : N.G.Walk s t) (hs : N.Short p)
    (hw : ∀ e ∈ p.edges, N.w e ≤ W) (m : ℕ) (hm : 2*m < missing H p)
    (he : 0 ≤ ε) (hw0 : 0 ≤ W) (hR : 8 ≤ R*ε) :
    ∃ F, N.Valid F ∧ F.card ≤ 2*m ∧
      ∀ K, H ⊆ K → F ⊆ K → N.Valid K →
        ¬N.Route K s t (N.cost p + (2+ε)*W) →
        ∃ J, N.Valid J ∧ K ⊆ J ∧ N.Pays K J (d*(m+1)) R ε W ∧
          N.Route J s t (N.cost p + (2+ε)*W) := by
  obtain ⟨u,l,q,hp,hl,_⟩ := cut (H := H) p m (by omega)
  subst p
  rw [missing_append] at hm
  obtain ⟨v,r,g,hq,hr,_⟩ := cut (H := H) q.reverse m (by rw [missing_reverse]; omega)
  have hsp := Short.left l q hs
  have hsq := Short.right l q hs
  have hsr := Short.left r g (hq ▸ hsq.reverse : N.Short (r.append g))
  obtain ⟨A,hA,ha⟩ := alongCount l hsp H
  obtain ⟨B,hB,hb⟩ := alongCount r.reverse hsr.reverse H
  rw [hl] at hA
  rw [missing_reverse,hr] at hB
  refine ⟨buy H l ∪ buy H r.reverse,(buy_valid _).union (buy_valid _),?_,?_⟩
  · apply (card_union_le _ _).trans
    apply (Nat.add_le_add (buy_card _) (buy_card _)).trans
    rw [hl,missing_reverse,hr]
    omega
  intro K inc hF hv bad
  have eq : q = g.reverse.append r.reverse := by
    simpa using congrArg Walk.reverse hq
  rw [eq] at hs bad hw ⊢
  have hleft := buy_uses l inc (subset_union_left.trans hF)
  have hright := buy_uses r.reverse inc (subset_union_right.trans hF)
  let J := K ∪ buy K g.reverse
  have sub : K ⊆ J := subset_union_left
  have paid : Uses J g.reverse := buy_uses _ sub subset_union_right
  refine ⟨J,hv.union (buy_valid _),sub,?_,?_⟩
  · have hmid (e) (h : e ∈ g.reverse.edges) := hw e (by simp only [Walk.edges_append,List.mem_append]; exact Or.inr (Or.inl h))
    have c := chargeTwo l g.reverse r.reverse hs hleft paid hright sub (L.mono inc) hmid
      A B hA hB ha hb
      he hw0 hR bad
    have hcost : J.card ≤ K.card + missing K g.reverse :=
      (card_union_le _ _).trans (Nat.add_le_add_left (buy_card _) _)
    have hmul := Nat.mul_le_mul_left (d*(m+1)) hcost
    rw [Nat.mul_add _ K.card] at hmul
    unfold Pays
    omega
  · refine ⟨_,(uses_append _ _).mpr ⟨hleft.mono sub,
      (uses_append _ _).mpr ⟨paid,hright.mono sub⟩⟩,?_⟩
    exact le_add_of_nonneg_right (by positivity)

theorem prepareTwo (L : N.Light d H) (m : ℕ) (he : 0 ≤ ε) (hR : 8 ≤ R*ε) (z : V × V) :
    ∃ F W, N.Valid F ∧ F.card ≤ 2*m ∧ 0 ≤ W ∧
      ∀ K, H ⊆ K → F ⊆ K → N.Valid K → ¬N.Good K z (2+ε) →
        ∃ J, N.Valid J ∧ K ⊆ J ∧ N.Pays K J (d*(m+1)) R ε W ∧ N.Good J z (2+ε) := by
  by_cases hz : Nonempty (N.G.Walk z.1 z.2)
  · obtain ⟨p,hp,hbest⟩ := best hz.some
    have hw := peak_bound p
    have good {J : Finset (Sym2 V)} (h : N.Route J z.1 z.2 (N.cost p + (2+ε)*N.peak p)) :
        N.Good J z (2+ε) := by
      intro r hr
      exact h.weaken (add_le_add (hp r) (mul_le_mul_of_nonneg_left (hbest r hr) (by positivity)))
    by_cases hs : missing H p ≤ 2*m
    · refine ⟨buy H p,N.peak p,buy_valid _,(buy_card _).trans hs,hw.1,?_⟩
      intro K hK hF _ h
      exact (h (good ⟨p,buy_uses _ hK hF,le_add_of_nonneg_right
        (mul_nonneg (by positivity) hw.1)⟩)).elim
    obtain ⟨F,hF,hc,h⟩ := endWalk L p hp hw.2 m (by omega) he hw.1 hR
    refine ⟨F,N.peak p,hF,hc,hw.1,?_⟩
    intro K inc hf hv hbad
    obtain ⟨J,hj,hi,hs',hr⟩ := h K inc hf hv (fun r => hbad (good r))
    exact ⟨J,hj,hi,hs',good hr⟩
  exact ⟨∅,0,by simp [Valid],by simp,le_rfl,fun _ _ _ _ h => (h (fun p => (hz ⟨p⟩).elim)).elim⟩

theorem twoBudget (N : Network V) (P : Finset (V × V)) (d m : ℕ)
    (he : 0 ≤ ε) (hR : 8 ≤ R*ε) :
    ∃ J, N.Spans P J (2+ε) ∧
      d*(m+1)*J.card ≤ d*(m+1)*(Fintype.card V*d + P.card*(2*m)) +
        72*(Fintype.card V*(Fintype.card V*(R+1))) := by
  obtain ⟨H,hH,hc,hL⟩ := N.initLight d
  choose F W hF hf hw h using prepareTwo hL m he hR
  let I := H ∪ P.biUnion F
  have hi : N.Valid I := hH.union (validUnion P hF)
  have hsize : I.card ≤ Fintype.card V*d + P.card*(2*m) :=
    (card_union_le _ _).trans (Nat.add_le_add hc
      (card_biUnion_le_card_mul P F _ (fun z _ => hf z)))
  obtain ⟨J,_,hs,hb⟩ := complete (c := 2+ε) (I := I) (M := d*(m+1)) (R := R) P W he
    (fun z hz K inc => h z K (subset_union_left.trans inc)
      ((inUnion F hz).trans (subset_union_right.trans inc)))
    I Subset.rfl hi 0 (fun z _ => hw z)
  exact ⟨J,hs,(Nat.le_add_right _ _).trans
    (hb.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hsize) _))⟩

theorem completeTwo (N : Network V) (P : Finset (V × V)) (d R : ℕ)
    (he : 0 ≤ ε) (hR : 8 ≤ R*ε) (hd : 0 < d) (h : P.card ≤ d^3) :
    ∃ J, N.Spans P J (2+ε) ∧
      J.card ≤ (3+72*(R+1))*Fintype.card V*d := by
  let n := Fintype.card V
  let m := n/d^2
  let M := d*(m+1)
  obtain ⟨J,hJ,hc⟩ := N.twoBudget P d m he hR
  have h0 : n ≤ d^2*(m+1) := (Nat.lt_mul_div_succ n (by positivity : 0 < d^2)).le
  have h1 : P.card*(2*m) ≤ 2*n*d := by
    calc
      _ ≤ d^3*(2*m) := Nat.mul_le_mul_right _ h
      _ = 2*(d^2*m)*d := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_div_le n _))
  have h2 : 72*(n*(n*(R+1))) ≤ M*(72*(R+1)*n*d) := by
    calc
      _ ≤ 72*(n*(d^2*(m+1)*(R+1))) := by gcongr
      _ = _ := by unfold M; ring
  refine ⟨J,hJ,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < M by unfold M; positivity)
  apply hc.trans
  calc
    _ ≤ M*(n*d+2*n*d) + M*(72*(R+1)*n*d) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_left h1 _)) h2
    _ = _ := by unfold M n; ring

/-- Theorem 1.1, integer third-power version, with all ε costs explicit. -/
theorem theorem11 (N : Network V) (P : Finset (V × V)) (he : 0 < ε) :
    ∃ J, N.Spans P J (2+ε) ∧
      J.card^3 ≤ (2*(3+72*(⌈8/ε⌉₊+1)))^3 * (Fintype.card V)^3 * P.card := by
  by_cases hz : P = ∅
  · subst P
    exact ⟨∅,by simp [Spans,Valid],by simp⟩
  obtain ⟨d,hd,hp,hu⟩ := rounding P.card 3 (by decide) (card_pos.mpr (nonempty_iff_ne_empty.mpr hz))
  let R := ⌈8/ε⌉₊
  have hR : 8 ≤ (R : ℝ)*ε := (div_le_iff₀ he).mp (Nat.le_ceil _)
  obtain ⟨J,hJ,hc⟩ := N.completeTwo P d R he.le hR hd hp
  refine ⟨J,hJ,(Nat.pow_le_pow_left hc 3).trans ?_⟩
  rw [mul_pow]
  apply (Nat.mul_le_mul_left _ hu).trans
  exact le_of_eq (by unfold R; ring)

end LocalError.Network
