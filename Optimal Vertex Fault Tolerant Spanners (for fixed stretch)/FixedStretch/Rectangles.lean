import FixedStretch.Budget

namespace FixedStretch.Rectangle
open Finset SimpleGraph Grouping
attribute [local instance] Classical.propDecidable
set_option synthInstance.maxSize 1024
variable {X : Type} [Fintype X] [DecidableEq X]

theorem record (A B : Finset X) (f : ℕ) :
    ∃ e : SimpleGraph X → Fin (2^(2*f*width (Fintype.card X))),
    ∀ H K, (links H A B).card ≤ f → (links K A B).card ≤ f →
      e H = e K → Valid A B f H K := by
  let n := Fintype.card X
  have hcard : Fintype.card (Sym2 X) ≤ n*n := by
    simpa [Fintype.card_prod,n] using
      Fintype.card_le_of_surjective _ (Sym2.mk_surjective (α := X))
  have hopt : Fintype.card (Option (Sym2 X)) ≤ 2^(2*width n) := by
    rw [Fintype.card_option, two_mul,pow_add]
    exact (show Fintype.card (Sym2 X)+1 ≤ (n+1)*(n+1) by nlinarith).trans
      (Nat.mul_le_mul (width_spec n) (width_spec n))
  obtain ⟨c,hc⟩ := shrink (fun H => pack f (links H A B)) (b := 2*f*width n) (by
    rw [Fintype.card_fun,Fintype.card_fin,show 2*f*width n = 2*width n*f by ring,pow_mul]
    exact Nat.pow_le_pow_left hopt _)
  refine ⟨c,?_⟩
  intro H K hH hK eq D _ a ha b hb e
  obtain ⟨he,hs⟩ := deleteEdges_adj.mp e
  have h : s(a,b) ∈ links H A B :=
    mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,he⟩,rfl⟩
  rw [pack_inj hH hK (hc H K eq)] at h
  obtain ⟨p,hp,hp'⟩ := mem_image.mp h
  have hk : s(a,b) ∈ K.edgeSet := hp' ▸ (show s(p.1,p.2) ∈ K.edgeSet from (mem_filter.mp hp).2)
  exact ⟨.cons (deleteEdges_adj.mpr ⟨hk,hs⟩) .nil,by simp⟩

omit [Fintype X] in
theorem join {A B U W : Finset X} {f : ℕ} {H K : SimpleGraph X}
    (h₁ : Valid (U \ A) W f H K) (h₂ : Valid A (W \ B) f H K)
    (h₃ : Valid A B f H K) : Valid U W f H K := by
  intro D hd a ha b hb e
  by_cases x : a ∈ A
  · by_cases y : b ∈ B
    · exact h₃ D hd a x b y e
    exact h₂ D hd a x b (mem_sdiff.mpr ⟨hb,y⟩) e
  exact h₁ D hd a (mem_sdiff.mpr ⟨ha,x⟩) b hb e

theorem sparse {U W : Finset X} {f r d : ℕ} (hr : 0 < r)
    (hd : 2*(ratio r)^2 ≤ scale r-(d+1))
    (ih : ∀ U W : Finset X, Solves U W f (budget (Fintype.card X) f r d U.card W.card))
    (A B : Finset X) :
    ∃ c : SimpleGraph X → Fin (2^(budget (Fintype.card X) f r (d+1) U.card W.card -
        2*Fintype.card X-1)),
      Large U W A B r → ∀ H K, (links H A B).card ≤ f → (links K A B).card ≤ f →
      c H = c K → Valid U W f H K := by
  by_cases h : Large U W A B r
  · obtain ⟨x,hx⟩ := ih (U \ A) W
    obtain ⟨y,hy⟩ := ih A (W \ B)
    obtain ⟨z,hz⟩ := record A B f
    let n := Fintype.card X
    obtain ⟨c,hc⟩ := shrink (fun H => ((x H,y H),z H))
        (b := budget n f r (d+1) U.card W.card - 2*n-1) (by
      simp only [Fintype.card_prod,Fintype.card_fin,← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      have := split_bound (n := Fintype.card X) (f := f) hr hd h
      unfold n
      omega)
    refine ⟨c,?_⟩
    intro _ H K hH hK eq
    obtain ⟨xy,ez⟩ := Prod.mk.inj (hc H K eq)
    obtain ⟨ex,ey⟩ := Prod.mk.inj xy
    exact join (hx H K ex) (hy H K ey) (hz H K hH hK ez)
  exact ⟨fun _ => ⟨0,by positivity⟩,fun hl => (h hl).elim⟩

theorem rectangles (r f d : ℕ) (hr : 0 < r) (hd : 2*(ratio r)^2 ≤ scale r-d)
    (U W : Finset X) : Solves U W f (budget (Fintype.card X) f r d U.card W.card) := by
  let n := Fintype.card X
  induction d generalizing U W with
  | zero =>
    obtain ⟨c,hc⟩ := shrink (fun (H : SimpleGraph X) (a : U) (b : W) => decide (H.Adj a b))
      (b := budget n f r 0 U.card W.card) (by
        simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,← pow_mul]
        rw [mul_comm W.card,budget,Nat.sub_zero,Nat.mul_div_cancel_left _ (scale_pos hr)]
        exact Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
    refine ⟨c,?_⟩
    intro H K eq D _ a ha b hb e
    obtain ⟨he,hs⟩ := deleteEdges_adj.mp e
    have hk : K.Adj a b := of_decide_eq_true
      ((congrFun (congrFun (hc H K eq) ⟨a,ha⟩) ⟨b,hb⟩).symm.trans (decide_eq_true he))
    exact ⟨.cons (deleteEdges_adj.mpr ⟨hk,hs⟩) .nil,by simp⟩
  | succ d ih =>
    obtain ⟨x,hx⟩ := dense U W r f hr
    choose y hy using sparse (U := U) (W := W) hr hd (ih (by omega))
    let L := budget n f r (d+1) U.card W.card
    let T := Fin (2^denseBits n r U.card W.card) ⊕
      ((Finset X × Finset X) × Fin (2^(L-2*n-1)))
    have ht : Fintype.card T ≤ 2^L := by
      have h₁ : denseBits n r U.card W.card + 1 ≤ L :=
        dense_bound hr (card_le_univ _) (card_le_univ _) hd
      have h₂ : 2*n + 1 ≤ L := by
        exact (show 2*n+1 ≤ tax n f by unfold tax; omega).trans
          ((room (d+1) n f).trans (Nat.le_add_left _ _))
      simp only [T,Fintype.card_sum,Fintype.card_fin,Fintype.card_prod,Fintype.card_finset,
        ← pow_add]
      change 2^denseBits n r U.card W.card + 2^(n+n+(L-2*n-1)) ≤ (2:ℕ)^L
      calc
        _ ≤ 2^(L-1)+2^(L-1) := by gcongr <;> omega
        _ = 2^L := by rw [← mul_two,← pow_succ,show L-1+1 = L by omega]
    have spec (H : SimpleGraph X) : ∃ t : T,
        (Rich H U W r f ∧ t = Sum.inl (x H)) ∨
        ∃ A B, Large U W A B r ∧ (links H A B).card ≤ f ∧ t = Sum.inr ((A,B),y A B H) := by
      by_cases h : Rich H U W r f
      · exact ⟨_,Or.inl ⟨h,rfl⟩⟩
      unfold Rich at h
      push Not at h
      obtain ⟨A,B,hl,hs⟩ := h
      exact ⟨_,Or.inr ⟨A,B,hl,hs,rfl⟩⟩
    choose code ok using spec
    obtain ⟨c,hc⟩ := shrink code ht
    refine ⟨c,?_⟩
    intro H K eq
    have e := hc H K eq
    rcases ok H with ⟨_,hH⟩ | ⟨A,B,hL,hs,hH⟩ <;>
      rcases ok K with ⟨hk,hK⟩ | ⟨C,E,_,ht',hK⟩ <;>
      rw [hH,hK] at e
    · exact hx H K (Sum.inl.inj e) hk
    · cases e
    · cases e
    · obtain ⟨he,ey⟩ := Prod.mk.inj (Sum.inr.inj e)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact hy A B hL H K hs ht' ey
end FixedStretch.Rectangle
