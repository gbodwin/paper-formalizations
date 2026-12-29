import FixedStretch.Cells
namespace FixedStretch.Transfer
open Finset SimpleGraph Grouping
attribute [local instance] Classical.propDecidable
variable {Y X : Type} [DecidableEq Y] [DecidableEq X] [Fintype X]
set_option synthInstance.maxSize 2048

def Promise (S : Finset Y) (p : Fin 4 → Y → X × X) (k : ℕ) (G : SimpleGraph X) :=
  ∀ y ∈ S, ∀ i : Fin 4, i.val < k → G.Adj (p i y).1 (p i y).2

def ClassCode (P : Finset (X × X)) (f b z : ℕ) (pred : SimpleGraph X → Prop) : Prop :=
  ∃ c : SimpleGraph X → Fin (2^b), ∀ H, ∃ Z ⊆ P, P.card ≤ z*Z.card ∧
    ∀ G K, c G = c H → c K = c H → pred G → pred K → ∀ e ∈ Z, Settled f G K e

def fingerprint (P : Finset (X × X)) (a r : ℕ) :=
  P.powerset.filter fun F => r*F.card ≤ 8*a*P.card

omit [Fintype X] [DecidableEq X] in
theorem number (P : Finset (X × X)) (a r L b : ℕ) (hr : 0 < r) (hl : 0 < L)
    (hw : width r*L*(8*a) ≤ r) (ha : 0 < a) (hb : 2*P.card ≤ b*L) :
    (fingerprint P a r).card ≤ 2^b := by
  have ht : 2*L ≤ 2^width r := by
    have hx : 1 ≤ width r := by unfold width; omega
    have hx' := Nat.mul_le_mul (Nat.mul_le_mul_right L hx) (show 2 ≤ 8*a by omega)
    rw [one_mul,mul_comm L] at hx'
    exact hx'.trans (hw.trans (Nat.le_of_lt (width_spec r)))
  apply (Nat.pow_le_pow_iff_left hl.ne').mp
  rw [← pow_mul]
  exact (entropy P a r L hr ht hw).trans (Nat.pow_le_pow_right (by decide) hb)

theorem layer (P : Finset (X × X)) (p : Fin 4 → Y → X × X) (S : Finset Y)
    (k : Fin 4) (f a r d b b' w cost z : ℕ)
    (hr : 0 < r) (ha : 0 < a) (hm : 2*r ≤ P.card)
    (hb : 8 ≤ b) (hb' : 8 ≤ b') (hbb : b ≤ r*b') (hd : 2*b ≤ d)
    (hda : 8*a ≤ r*d) (hz : 4*a ≤ z)
    (hc : (fingerprint P a r).card ≤ 2^w)
    (hp : ∀ y ∈ S, ∀ i, p i y ∈ P)
    (ht : Three S p)
    (hg : Reg S p k.val (r*d) b (r*(2*b)))
    (hden : P.card*(r*d) ≤ a*S.card)
    (tail : ∀ U ⊆ S, Reg U p (k.val+1) d b' (2*b) →
      P.card*d ≤ 64*a*U.card → ClassCode P f cost z (Promise U p (k.val+1))) :
    ClassCode P f (w+cost) z (Promise S p k.val) := by
  let s := next S p k P.card d b' (2*b)
  let A (H : SimpleGraph X) := P.filter fun e => H.Adj e.1 e.2
  have hsize : S.card ≤ P.card*(r*d) := by
    rw [← distribution (p k) P S (fun y hy => hp y hy k)]
    exact (sum_le_sum (fun x _ => hg.1 k le_rfl x)).trans_eq (by simp)
  let W := fingerprint P a r
  let U := fun F : W => run s P.toList ∅ F.val
  let Z := fun F : W => heavy s P (r*d/(4*a)) (U F)
  have hs (H : SimpleGraph X) : ∃ F : W, F.val ⊆ A H ∧ (∀ y ∈ U F, p k y ∈ F.val) ∧
      Disjoint (Z F) (A H) ∧
      (P.card ≤ 4*a*(Z F).card ∨
        U F ⊆ S ∧ Reg (U F) p (k.val+1) d b' (2*b) ∧ P.card*d ≤ 64*a*(U F).card) := by
    obtain ⟨F,hsub,hF,hn,hu,ho,hy,hdis,halt⟩ := round s P (A H) a r d ha hr
      (by omega) hda hden (fun y h => hp y h k) (hg.1 k le_rfl)
      (fun y _ => eleven S p k P.card d b' (2*b) y)
      (incoming hg hsize hbb hr) (admission hg ht hm hd hb hb')
      ⟨none,Subset.refl _,rfl⟩
    refine ⟨⟨F,mem_filter.mpr ⟨mem_powerset.mpr hsub,hn⟩⟩,hF,hy,hdis,?_⟩
    exact halt.imp_right fun h => ⟨hu,regular hu ho,h⟩
  choose F spec using hs
  let live (e : W) := U e ⊆ S ∧ Reg (U e) p (k.val+1) d b' (2*b) ∧
    P.card*d ≤ 64*a*(U e).card
  have cont (e : W) : ∃ g : SimpleGraph X → Fin (2^cost), live e →
      ∀ H, ∃ T ⊆ P, P.card ≤ z*T.card ∧ ∀ G K, g G = g H → g K = g H →
      Promise (U e) p (k.val+1) G → Promise (U e) p (k.val+1) K →
      ∀ a ∈ T, Settled f G K a := by
    by_cases h : live e
    · obtain ⟨g,hg'⟩ := tail _ h.1 h.2.1 h.2.2
      exact ⟨g,fun _ => hg'⟩
    exact ⟨fun _ => ⟨0,by positivity⟩,fun he => (h he).elim⟩
  choose g cg using cont
  obtain ⟨enc,henc⟩ := Rectangle.shrink (fun H => (F H,g (F H) H)) (b := w+cost) (by
    rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,pow_add]
    exact Nat.mul_le_mul_right _ hc)
  refine ⟨enc,?_⟩
  intro H
  have eq (G : SimpleGraph X) (he : enc G = enc H) :
      F G = F H ∧ g (F H) G = g (F H) H := by
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj (henc G H he)
    rw [e₁] at e₂
    exact ⟨e₁,e₂⟩
  rcases (spec H).2.2.2 with stop|go
  · refine ⟨Z (F H),filter_subset _ _,stop.trans (Nat.mul_le_mul_right _ hz),?_⟩
    intro G K he _ _ _ e hem D _ h
    rw [← (eq G he).1] at hem
    exact False.elim (disjoint_left.mp (spec G).2.2.1 hem (mem_filter.mpr
      ⟨(filter_subset _ _ hem),(deleteEdges_adj.mp h).1⟩))
  obtain ⟨T,hT,ht',good⟩ := cg (F H) go H
  refine ⟨T,hT,ht',?_⟩
  have step (G : SimpleGraph X) (he : enc G = enc H) (h : Promise S p k.val G) :
      Promise (U (F H)) p (k.val+1) G := by
    intro y hy i hi
    by_cases hj : i = k
    · subst i
      rw [← (eq G he).1] at hy
      exact (mem_filter.mp ((spec G).1 ((spec G).2.1 y hy))).2
    exact h y (go.1 hy) i (by omega)
  exact fun G K e e' q q' => good G K (eq G e).2 (eq K e').2 (step G e q) (step K e' q')

end FixedStretch.Transfer
