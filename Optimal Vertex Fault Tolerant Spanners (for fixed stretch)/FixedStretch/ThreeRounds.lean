import FixedStretch.LastRole
namespace FixedStretch.Transfer
open Finset SimpleGraph Grouping
variable {Y X : Type} [DecidableEq Y] [DecidableEq X] [Fintype X]
attribute [local instance] Classical.propDecidable

def inflate (a : ℕ) := 64*(64*(64*a))

omit [Fintype X] in
theorem three_sub {S U : Finset Y} {p : Fin 4 → Y → X × X}
    (ht : Three S p) (hs : U ⊆ S) : Three U p := by
  intro k i j hi hj hij w x z
  exact (card_le_card (inter_subset_inter (filter_subset_filter _ hs)
    (filter_subset_filter _ hs))).trans (ht k i j hi hj hij w x z)

theorem threeRounds (P : Finset (X × X)) (p : Fin 4 → Y → X × X) (S : Finset Y)
    (f a r c B L w : ℕ) (ha : 0 < a) (hr : 0 < r) (hB : 8 ≤ B)
    (hc : 32*inflate a*(f+1) ≤ c) (hm : 2*r ≤ P.card)
    (hl : 0 < L) (hw : width r*L*(8*inflate a) ≤ r) (hb : 2*P.card ≤ w*L)
    (hp : ∀ y ∈ S, ∀ i, p i y ∈ P) (hs : ∀ y ∈ S, Shape p y) (ht : Three S p)
    (hg : Reg S p 0 (r*(r*(r*(c*B)))) (r*(r*B)) (r*(2*(r*(r*B)))))
    (hden : P.card*(r*(r*(r*(c*B)))) ≤ a*S.card) :
    ClassCode P f (3*w) (4*inflate a) (fun _ => True) := by
  have hc' : 8*inflate a ≤ c := by
    have := Nat.le_mul_of_pos_right (32*inflate a) (show 0 < f+1 by omega)
    omega
  have hc'' : 2 ≤ c := by unfold inflate at hc'; omega
  have hn (a' : ℕ) (h : 0 < a') (h' : a' ≤ inflate a) :
      (fingerprint P a' r).card ≤ 2^w :=
    number P a' r L w hr hl
      ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h')).trans hw) h hb
  have h₁ := Nat.le_mul_of_pos_left B hr
  have h₂ := Nat.le_mul_of_pos_left (r*B) hr
  have h₃ := Nat.le_mul_of_pos_right c (by omega : 0 < B)
  have h₄ := Nat.le_mul_of_pos_left (c*B) hr
  have h₅ := Nat.le_mul_of_pos_left (r*(c*B)) hr
  have h₆ := Nat.le_mul_of_pos_left (r*(r*(c*B))) hr
  have he : 2*B ≤ c*B := Nat.mul_le_mul_right _ hc''
  have hd : 2*(r*B) ≤ r*(c*B) := by rw [mul_left_comm]; exact Nat.mul_le_mul_left _ he
  have hd' : 2*(r*(r*B)) ≤ r*(r*(c*B)) := by rw [mul_left_comm]; exact Nat.mul_le_mul_left _ hd
  have target : ClassCode P f (w+(w+(w+0))) (4*inflate a) (Promise S p 0) := by
    apply layer P p S 0 f a r (r*(r*(c*B))) (r*(r*B)) (r*B) w (w+(w+0))
      (4*inflate a) hr ha hm (by omega) (by omega) le_rfl hd'
      (by unfold inflate at hc'; omega) (by unfold inflate; omega)
      (hn _ ha (by unfold inflate; omega)) hp ht hg hden
    intro U hu gu du
    have sub₁ := three_sub ht hu
    apply layer P p U 1 f (64*a) r (r*(c*B)) (r*B) B w (w+0)
      (4*inflate a) hr (by omega) hm (by omega) hB le_rfl hd
      (by unfold inflate at hc'; omega) (by unfold inflate; omega)
      (hn _ (by omega) (by unfold inflate; omega)) (fun _ hx => hp _ (hu hx)) sub₁
      (by rw [show r*(2*(r*B)) = 2*(r*(r*B)) by ring]; exact gu) du
    intro V hv gv dv
    have sub₂ := three_sub sub₁ hv
    apply layer P p V 2 f (64*(64*a)) r (c*B) B B w 0
      (4*inflate a) hr (by omega) hm hB hB h₁ he
      (by unfold inflate at hc'; omega) (by unfold inflate; omega)
      (hn _ (by omega) (by unfold inflate; omega)) (fun _ hx => hp _ (hu (hv hx))) sub₂
      (by rw [show r*(2*B) = 2*(r*B) by ring]; exact gv) dv
    intro T hT gT dT
    have inc := hT.trans (hv.trans hu)
    refine finish P p T (inflate a) (c*B) B (2*B) f (4*inflate a)
      (fun _ hx => hp _ (inc hx)) (fun _ hx => hs _ (inc hx)) gT dT ?_ (by omega)
    have hpos : 0 < inflate a := by unfold inflate; positivity
    calc
      _ = (24*inflate a*f)*B := by ring
      _ < (32*inflate a*(f+1))*B := by
        apply Nat.mul_lt_mul_of_pos_right _ (by omega)
        nlinarith
      _ ≤ c*B := Nat.mul_le_mul_right _ hc
  rw [show 3*w = w+(w+(w+0)) by omega]
  obtain ⟨enc,ok⟩ := target
  refine ⟨enc,fun H => ?_⟩
  obtain ⟨Z,hZ,hm',h⟩ := ok H
  exact ⟨Z,hZ,hm',fun G K e e' _ _ => h G K e e' (by intro y hy i hi; omega)
    (by intro y hy i hi; omega)⟩

end FixedStretch.Transfer
