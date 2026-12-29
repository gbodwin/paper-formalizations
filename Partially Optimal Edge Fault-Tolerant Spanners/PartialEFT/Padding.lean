import PartialEFT.Order
namespace PartialEFT.Graph
open Finset
open scoped ENNReal
variable {V E : Type} {G : Graph V E} {n : ℕ} {s t : V} {p : List E}

def pad (G : Graph V E) (n : ℕ) : Graph (V ⊕ Fin n) E where
  left e := .inl (G.left e)
  right e := .inl (G.right e)
  loopless e := by simp [G.loopless e]
  simple e d h := G.simple e d (by simpa using h)

theorem padded (w : G.Walk s t p) :
    (G.pad n).Walk (.inl s) (.inl t) p := by
  induction w with
  | nil => exact .nil _
  | cons l _ ih => exact .cons (by simpa [Link,pad] using l) ih

theorem unpad {x y : V ⊕ Fin n} (w : (G.pad n).Walk x y p) (o : V) :
    G.Walk (Sum.elim id (fun _ => o) x) (Sum.elim id (fun _ => o) y) p := by
  induction w with
  | nil => exact .nil _
  | cons l _ ih =>
    apply Walk.cons _ ih
    rcases l with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr ⟨rfl,rfl⟩

theorem pad_dist (G : Graph V E) (n : ℕ) (w : E → ℝ≥0∞) (H : Finset E) (s t : V) :
    (G.pad n).dist w H (.inl s) (.inl t) = G.dist w H s t := by
  apply le_antisymm
  · apply le_iInf
    rintro ⟨p,h,m⟩
    exact route (p := p) ⟨padded h,m⟩
  · apply le_iInf
    rintro ⟨p,h,m⟩
    exact route (p := p) ⟨unpad h s,m⟩

theorem pad_eft [LinearOrder E] {w : E → ℝ≥0∞} {D H : Finset E} {f r : ℕ}
    (h : (G.pad n).EFT w D H f r) : G.EFT w D H f r := by
  refine ⟨h.1,fun F sub b x y => ?_⟩
  simpa only [pad_dist] using h.2 F sub b (.inl x) (.inl y)

end PartialEFT.Graph

namespace PartialEFT.Incidence
open Finset Graph
variable {N f C : ℕ}

/-- An exact-order graph witnessing both terms for k=7. -/
def Witness (N f A : ℕ) : Prop :=
  ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : LinearOrder E)
    (G : Graph V E), Fintype.card V = N ∧
    ∀ H : Finset E, G.EFT (fun _ => 1) univ H f 13 →
      H = univ ∧ f^3*N^8 ≤ A*H.card^7 ∧ f*N ≤ 6*H.card

/-- Geometry-free range. The additive term already dominates here. -/
theorem quartic (n : 2 ≤ N) (cap : f ≤ N) (big : N ≤ f^4) : Witness N f (6^7) := by
  obtain ⟨V,E,iv,ie,io,G,eq,h⟩ := linear_term n cap
  refine ⟨V,E,iv,ie,io,G,eq,fun H eft => ?_⟩
  obtain ⟨u,b⟩ := h 13 H eft
  refine ⟨u,?_,b⟩
  calc
    f^3*N^8 = f^3*N^7*N := by ring
    _ ≤ f^3*N^7*f^4 := Nat.mul_le_mul_left _ big
    _ = (f*N)^7 := by ring
    _ ≤ (6*H.card)^7 := Nat.pow_le_pow_left b _
    _ = _ := mul_pow _ _ _

/-- Pick the last scale meeting both the copying budget and the vertex cap. -/
def fits (N f q : ℕ) := q ≤ f ∧ 16^2*q^21*f ≤ N^2

def loss (C : ℕ) := (4*C)^11 + 2^26

theorem pickScale (n : 2^29 ≤ N) (cap : f ≤ N) (hf : 2 ≤ f) :
    ∃ i, fits N f (fieldSize i) ∧ ¬fits N f (4*fieldSize i) := by
  classical
  have start : fits N f (fieldSize 0) := by
    change 2 ≤ f ∧ 2^29*f ≤ N^2
    exact ⟨hf,(Nat.mul_le_mul n cap).trans (sq N).ge⟩
  have stop : ∃ i, ¬fits N f (fieldSize (i+1)) :=
    ⟨f,fun b => by have := field_ge (f+1); have := b.1; omega⟩
  let i := Nat.find stop
  have nextFail : ¬fits N f (fieldSize (i+1)) := Nat.find_spec stop
  have eq : fieldSize (i+1) = 4*fieldSize i := by
    unfold fieldSize
    rw [pow_succ]
    ring
  rw [eq] at nextFail
  refine ⟨i,?_,nextFail⟩
  by_cases z : i = 0
  · rwa [z]
  have prev := Nat.find_min stop (show i-1 < Nat.find stop by change i-1 < i; omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at prev
  exact not_not.mp prev

theorem size_bracket {q a : ℕ} (growth : N ≤ (C*f)^11)
    (ok : fits N f q) (fail : ¬fits N f (4*q)) (pos : 0 < a)
    (ab : a*(q*a) ≤ f) (fl : f ≤ 4*q*a^2) :
    16*q^11*a ≤ N ∧ N ≤ loss C * (q^11*a) := by
  constructor
  · have b : (16*q^11*a)^2 ≤ N^2 := calc
      _ = 16^2*q^21*(a*(q*a)) := by ring
      _ ≤ 16^2*q^21*f := Nat.mul_le_mul_left _ ab
      _ ≤ _ := ok.2
    exact le_of_not_gt fun e => b.not_gt (Nat.pow_lt_pow_left e (by decide))
  · by_cases b : 4*q ≤ f
    · have lt : N^2 < 16^2*(4*q)^21*f := lt_of_not_ge (fun x => fail ⟨b,x⟩)
      have e : N^2 < (2^26*(q^11*a))^2 := lt.trans_le (calc
        _ ≤ 16^2*(4*q)^21*(4*q*a^2) := Nat.mul_le_mul_left _ fl
        _ = _ := by ring)
      apply le_trans _ (Nat.mul_le_mul_right _ (show 2^26 ≤ loss C from Nat.le_add_left _ _))
      exact le_of_not_gt fun h => e.not_ge (Nat.pow_le_pow_left h.le _)
    · calc
        N ≤ (C*f)^11 := growth
        _ ≤ (C*(4*q))^11 := Nat.pow_le_pow_left (Nat.mul_le_mul_left C (by omega)) _
        _ = (4*C)^11*q^11 := by rw [← mul_pow]; ring
        _ ≤ _ := Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_mul_of_pos_right _ pos)

end PartialEFT.Incidence
