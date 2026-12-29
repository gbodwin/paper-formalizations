import Better.Corner
import Better.PricesMiddle

namespace Better.Balls
open Finset Layers

/-- One graph and demand set have both an oversized consistent
overlay and a linear exact preserver. The scale is in the interior of
the spanner range, but we do not assert that a completion run must issue
these requests. -/
theorem shortcut_family {j t K L : ℕ} (hj : 0 < j) (ht : t = 2^j)
    (big : K+1 < t) (sep : L < t) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (P : Finset (V × V))
        (π : Scheme G) (H T : SimpleGraph V),
      Fintype.card V = t^14 ∧ P.card = t^10 ∧
      BalancedInput L (t^27) (t^2) (2*t^3) (Fintype.card V) P.card ∧
      (∀ q ∈ P, G.edist q.1 q.2 = ↑(t^7-1 : ℕ)) ∧
      Consistent π ∧ H.edgeSet = overlay π P ∧ H ≤ G ∧
      (∀ q ∈ P, H.edist q.1 q.2 = G.edist q.1 q.2) ∧
      K*t^2*Fintype.card V < H.edgeSet.ncard ∧
      T ≤ G ∧ T.edgeSet.ncard ≤ Fintype.card V ∧
      (∀ q ∈ P, T.edist q.1 q.2 = G.edist q.1 q.2) := by
  classical
  let l := t^7-1
  have two : 2 ≤ t := by omega
  have pow : 2^7 ≤ t^7 := Nat.pow_le_pow_left two 7
  have hl : 1 < l := by unfold l; omega
  have hl' : 0 < l := by omega
  have size : l+1 = t^7 := by unfold l; omega
  have width : t^7 = 2^(j*7) := by rw [ht,pow_mul]
  obtain ⟨W,inst,card,⟨d⟩,⟨lines⟩⟩ := field_width (l := l) (by omega : 0 < j*7)
    (size.trans width).le
  rw [← width] at card
  obtain ⟨A,_,ha⟩ := exists_subset_card_eq (show t^5 ≤ (univ : Finset W).card by
    rw [card_univ,card]; exact Nat.pow_le_pow_right (by omega) (by decide))
  have m : Fintype.card (Point l W) = t^14 := by
    unfold Point
    rw [Fintype.card_prod,Fintype.card_fin,card,size]
    ring
  have p : (across l A).card = t^10 := by rw [across_card,ha]; ring
  obtain ⟨T,ts,tc,te⟩ := across_tree hl d lines A
  obtain ⟨H,eq,sub,he⟩ := overlay_preserves (Layers.choose hl' d lines) (across l A)
  refine ⟨Point l W,inferInstance,graph l W,across l A,Layers.choose hl' d lines,
    H,T,m,p,?_,?_,consistent hl' d lines,eq,sub,he,?_,ts,tc,te⟩
  · rw [m,p]; exact saturated sep
  · intro q hq
    obtain ⟨x,_,rfl⟩ := mem_image.mp hq
    simpa only [anchors,Nat.sub_zero] using forward_distance lines (anchors l x).1
      (anchors l x).2 hl'
  rw [m,eq]
  apply lt_of_lt_of_le _ (across_lower hl' d lines A)
  rw [ha]
  have pos : 0 < t := by omega
  have strict : K*t^6+1 < t^7 := by
    have a := Nat.mul_lt_mul_of_pos_right big (show 0 < t^6 by positivity)
    rw [add_mul,one_mul,← pow_succ'] at a
    have : 0 < t^6 := by positivity
    exact lt_of_le_of_lt (Nat.add_le_add_left this _) a
  calc
    _ = (t^5)^2*(K*t^6) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_left (show K*t^6 < l by unfold l; omega) (by positivity)

/-- No constant works for the rule that accepts an arbitrary consistent
choice and pays for all of its edges in the balanced local replacement. -/
theorem no_uniform_overlay (L K : ℕ) :
    ∃ t > L, ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (P : Finset (V × V))
        (π : Scheme G) (T : SimpleGraph V),
      Fintype.card V = t^14 ∧ P.card = t^10 ∧
      BalancedInput L (t^27) (t^2) (2*t^3) (Fintype.card V) P.card ∧
      Consistent π ∧ K*t^2*Fintype.card V < (overlay π P).ncard ∧
      T ≤ G ∧ T.edgeSet.ncard ≤ Fintype.card V ∧
      (∀ q ∈ P, T.edist q.1 q.2 = G.edist q.1 q.2) := by
  let j := L+K+2
  have high : j < 2^j := Nat.lt_pow_self (by decide)
  have s : L < 2^j := (show L ≤ j by unfold j; omega).trans_lt high
  have k : K+1 < 2^j := (show K+1 ≤ j by unfold j; omega).trans_lt high
  obtain ⟨V,inst,G,P,π,H,T,m,p,scale,_,con,eq,_,_,cost,sub,small,kept⟩ :=
    shortcut_family (j := j) (by unfold j; omega) rfl k s
  exact ⟨_,s,V,inst,G,P,π,T,m,p,scale,con,by rwa [← eq],sub,small,kept⟩
end Better.Balls
