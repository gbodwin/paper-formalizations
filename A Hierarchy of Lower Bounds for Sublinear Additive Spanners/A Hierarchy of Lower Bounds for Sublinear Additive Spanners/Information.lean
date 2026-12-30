import Removed
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)

variable {left : X → V} {right : Y → V} {A : Finset (X × Y)}
  (B : Basis V left right A d r) {f : ℕ → ℝ}

def predicate (b : ↥A → Bool) (q : X × Y) := ∃ h : q ∈ A, b ⟨q,h⟩=true
theorem values (b : ↥A → Bool) (q : ↥A) : predicate b q.val ↔ b q=true := by
  exact ⟨fun ⟨_,e⟩ => e,fun e => ⟨q.property,e⟩⟩
def sample (b : ↥A → Bool) := masked B (predicate b)
include B in
theorem bits {s : ℕ} (O : Oracle V f s) (hf : f d < ((d+2*r:ℕ):ℝ)) :
    A.card ≤ s := by
  have transfer (a b : ↥A → Bool) (e : O.encode (sample B a)=O.encode (sample B b))
      (q : ↥A) (h : a q=true) : b q=true := by
    obtain ⟨x,v,w⟩ := O.stretch (sample B a) _ _ _ (shortest B q ((values a q).mpr h))
    rw [e] at v
    obtain ⟨j,p,y⟩ := O.sound _ _ _ _ v
    by_contra n
    have z := slow B q p
    rw [ite_eq_right (mt (values b q).mp n)] at z
    exact (not_le_of_gt ((y.trans w).trans_lt hf)) (by exact_mod_cast z)
  have inj : Function.Injective (fun b => O.encode (sample B b)) := by
    intro a b e
    funext q
    exact Bool.eq_iff_iff.mpr ⟨transfer _ _ e q,transfer _ _ e.symm q⟩
  have k := Fintype.card_le_of_injective _ inj
  simp only [Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Fintype.card_coe] at k
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp k

theorem lower [Nonempty V] [Fintype V] {n} {w : ℝ} (s : splitMask B)
    (hv : Fintype.card V≤n) (hq : w≤A.card) (hf : f d < ((d+2*r:ℕ):ℝ)) : Hard n f w := by
  obtain ⟨ι⟩ : Nonempty (V ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact hv)
  constructor
  · refine ⟨Pad.graph ι (masked B fun _ => True), ?_⟩
    intro E hE
    obtain ⟨D,g,hD⟩ := Pad.restrict ι hE
    exact hq.trans (by exact_mod_cast (edges B s hf g).trans hD)
  intro j O
  exact hq.trans (by exact_mod_cast bits B (Pad.oracle ι O) hf)

variable (p : Label F ≃ X) (s : Label J ≃ Y)

theorem copied (u : splitMask B) (t : ℕ) (f g : Site F J × Site F J → Prop)
    (cover : ∀ z, f z ∨ g z) (x y : Expanded F J t V)
    (e : product F J P p s B t (fun _ => True) x y) :
    product F J P p s B t f x y ∨ product F J P p s B t g x y := by
  have step {a b} (z : Piece F J P t (inner F J p s B (fun _ => True)) a b) :
      Piece F J P t (inner F J p s B f) a b ∨ Piece F J P t (inner F J p s B g) a b := by
    cases z with
    | part j => exact .inl (.part j)
    | @inner i x v w hi k j =>
      have full := B.mono (gate F J p s (fun _ => True) i x) (fun _ => True)
        (fun _ _ => trivial) v w j
      have both (z : X × Y) : gate F J p s f i x z ∨ gate F J p s g i x z := by
        by_cases h : gate F J p s f i x z
        · exact Or.inl h
        unfold gate at h
        push Not at h
        obtain ⟨q,a,b,c⟩ := h
        right
        intro w v u
        rw [owner F J p s (v.trans a.symm) (u.trans b.symm)]
        exact (cover _).resolve_left c
      exact (u _ _ both _ _ full).imp (.inner hi k) (.inner hi k)
  rcases e with h|h
  · exact (step h).imp Or.inl Or.inl
  exact (step h).imp Or.inr Or.inr
end Tower
end
