import LocalError.Charge
import LocalError.PlusTwo

namespace LocalError.Network
open SimpleGraph Finset
variable {V : Type} [Fintype V] [DecidableEq V] {N : Network V}
    {H : Finset (Sym2 V)} {s t : V} {d R : ℕ} {W ε : ℝ}

def Pays (N : Network V) (K J : Finset (Sym2 V)) (M R : ℕ) (ε W : ℝ) : Prop :=
  M * J.card + 72 * N.score K R ε W ≤ M * K.card + 72 * N.score J R ε W

theorem prepareWalk (L : N.Light d H) (p : N.G.Walk s t) (hs : N.Short p)
    (hw : ∀ e ∈ p.edges, N.w e ≤ W) (m : ℕ) (hm : 2*m < missing H p)
    (he : 0 ≤ ε) (hw0 : 0 ≤ W) (hR : 8 ≤ R*ε) :
    ∃ F, N.Valid F ∧ F.card ≤ 2*m ∧
      ∀ K, H ⊆ K → F ⊆ K → N.Valid K →
        ¬N.Route K s t (N.cost p + (6+ε)*W) →
        ∃ J, N.Valid J ∧ K ⊆ J ∧ N.Pays K J (d^2*(m+1)) R ε W ∧
          N.Route J s t (N.cost p + (6+ε)*W) := by
  obtain ⟨u,l,q,hp,hl,f,hf,ef,wf⟩ := cut (H := H) p m (by omega)
  subst p
  rw [missing_append] at hm
  obtain ⟨v,r,g,hq,hr,z,hz,ez,wz⟩ := cut (H := H) q.reverse m (by rw [missing_reverse]; omega)
  have hsp := Short.left l q hs
  have hsq := Short.right l q hs
  have hsr := Short.left r g (hq ▸ hsq.reverse : N.Short (r.append g))
  have wq (e : Sym2 V) (he : e ∈ q.reverse.edges) : N.w e ≤ W := by
    apply hw
    simp only [Walk.edges_append,List.mem_append]
    exact Or.inr (by simpa using he)
  obtain ⟨A,hA,ha⟩ := endSet L l hsp (fun e he => hw e (by simp [he])) ⟨f,hf,ef,hw _ wf⟩
  obtain ⟨B,hB,hb⟩ := endSet L r hsr
    (fun e he => wq e (by rw [hq]; simp [he])) ⟨z,hz,ez,wq _ wz⟩
  rw [hl] at hA
  rw [hr] at hB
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
    have c := charge l g.reverse r.reverse hs hleft paid hright sub (L.mono inc) hmid
      A B hA hB (fun a h => (ha a h).mono inc) (fun b h => (hb b h).reverse.mono inc)
      he hw0 hR bad
    have hcost : J.card ≤ K.card + missing K g.reverse :=
      (card_union_le _ _).trans (Nat.add_le_add_left (buy_card _) _)
    have hmul := Nat.mul_le_mul_left (d^2*(m+1)) hcost
    rw [Nat.mul_add _ K.card] at hmul
    unfold Pays
    omega
  · refine ⟨_,(uses_append _ _).mpr ⟨hleft.mono sub,
      (uses_append _ _).mpr ⟨paid,hright.mono sub⟩⟩,?_⟩
    exact le_add_of_nonneg_right (by positivity)

theorem prepare (L : N.Light d H) (m : ℕ) (he : 0 ≤ ε) (hR : 8 ≤ R*ε) (z : V × V) :
    ∃ F W, N.Valid F ∧ F.card ≤ 2*m ∧ 0 ≤ W ∧
      ∀ K, H ⊆ K → F ⊆ K → N.Valid K → ¬N.Good K z (6+ε) →
        ∃ J, N.Valid J ∧ K ⊆ J ∧ N.Pays K J (d^2*(m+1)) R ε W ∧ N.Good J z (6+ε) := by
  by_cases hz : Nonempty (N.G.Walk z.1 z.2)
  · obtain ⟨p,hp,hbest⟩ := best hz.some
    have hw := peak_bound p
    have good {J : Finset (Sym2 V)} (h : N.Route J z.1 z.2 (N.cost p + (6+ε)*N.peak p)) :
        N.Good J z (6+ε) := by
      intro r hr
      exact h.weaken (add_le_add (hp r) (mul_le_mul_of_nonneg_left (hbest r hr) (by positivity)))
    by_cases hs : missing H p ≤ 2*m
    · refine ⟨buy H p,N.peak p,buy_valid _,(buy_card _).trans hs,hw.1,?_⟩
      intro K hK hF _ h
      exact (h (good ⟨p,buy_uses _ hK hF,le_add_of_nonneg_right
        (mul_nonneg (by positivity) hw.1)⟩)).elim
    obtain ⟨F,hF,hc,h⟩ := prepareWalk L p hp hw.2 m (by omega) he hw.1 hR
    refine ⟨F,N.peak p,hF,hc,hw.1,?_⟩
    intro K inc hf hv hbad
    obtain ⟨J,hj,hi,hs',hr⟩ := h K inc hf hv (fun r => hbad (good r))
    exact ⟨J,hj,hi,hs',good hr⟩
  exact ⟨∅,0,by simp [Valid],by simp,le_rfl,fun _ _ _ _ h => (h (fun p => (hz ⟨p⟩).elim)).elim⟩

end LocalError.Network
