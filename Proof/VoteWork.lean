import Schedule
namespace LightEFTSpanners.NativeWeighted.Layers.Sampler
open Finset LightSpanners.FiniteSampling FiniteProbability
open scoped NNReal
variable {n m q b f a : ℕ}
variable {G : Graph (Fin n) (Fin m)} {w : Fin m → ℝ≥0} {t : ℝ≥0}
variable {A H : Ids m} {T : Fin (q+1) → Ids m} {es R : List (Fin m)} {e : Fin m}
attribute [local instance] Classical.propDecidable
variable {d : Rows n m} {r : ℚ}
open Raw Raw.Binary CorrectedRuntime

def draws (x : ℕ) := 128*(x+1+5)*(x+1)
def slots (x : ℕ) := x*draws x*x*x
def register (x : ℕ) := 256*(slots x + draws x + (x+2)^2 + 1)
def capTest (x : ℕ) :=
  (distanceBudget x+1)*arithmeticFee (register x) +
    (64*x^4+16*(x+1))*arithmeticFee (register x)
def budget (x : ℕ) :=
  (slots x * register x + (slots x + 1 + x*x + x)*64*arithmeticFee (register x)) +
    x*(x*(draws x*capTest x))

theorem budget_poly : BoundedByPoly (fun x : ℕ => x) budget := by
  have hx : BoundedByPoly (fun x : ℕ => x) (fun x => x) := .base (fun _ => le_rfl)
  unfold budget capTest register slots draws distanceBudget arithmeticFee scratch heavy move
  dsimp only
  with_reducible
    repeat' first | exact hx | apply BoundedByPoly.const | apply BoundedByPoly.add |
      apply BoundedByPoly.mul | apply BoundedByPoly.pow

theorem dimensions {x l s : ℕ} (hx : size n m ≤ x) (hl : l ≤ m) (hq : q < m)
    (hf : 2*f ≤ q) (hs : s ≤ x) :
    let a := reps (size n m) s
    let V := volume m q a l
    let u := bits (size n m) m q a l f s
    a ≤ draws x ∧ V ≤ slots x ∧ u+2 ≤ register x ∧
      V*u ≤ slots x*register x ∧ 256*(V+a+(x+2)^2+1) < 2^register x := by
  intro a V u
  have h₁ : a ≤ draws x := by
    unfold a reps draws digits
    have hh := Nat.log2_le_self (size n m)
    gcongr;omega
  have hm : m+1 ≤ x := by unfold size at hx;omega
  have h₂ : V ≤ slots x := by unfold V volume slots;gcongr <;> omega
  have h₃ : u ≤ V + divisor f + size n m*(s+1)+1 := Fair.width_bound _ _ _ _
  have hd : divisor f ≤ x+2 := by unfold divisor;omega
  have hh : size n m*(s+1) ≤ (x+2)*(x+2) := by gcongr <;> omega
  have h₄ : u+2 ≤ register x := by unfold register;rw [sq];nlinarith
  refine ⟨h₁,h₂,h₄,Nat.mul_le_mul h₂ (by omega),?_⟩
  apply lt_of_le_of_lt _ (Nat.lt_two_pow_self (n:=register x))
  unfold register;gcongr

theorem query_width {x : ℕ} (hn : n+1 ≤ x) (hb : b ≤ x) : width n b ≤ register x := by
  apply le_trans (width_polynomial n b)
  unfold register space
  have h₁ : n*(b+1) ≤ x*(x+1) := by gcongr;omega
  have h₂ : 4*n*n ≤ 4*x*x := by gcongr <;> omega
  nlinarith

def queryCharge (d : Rows n m) (r : ℚ) (b x : ℕ) (B : Ids m) (e : Fin m)
    (U S : Ids m) :=
  (query d r b B e U S).2 +
    ((Tariff.table d (B ∪ (S ∩ U))).2+8+16*(m+1))*arithmeticFee (register x)

theorem query_cost {x : ℕ} (hd : Represents d G w A b) (hr : Fits b r)
    (ht : (r:ℝ) = (t:ℝ)) (he : e ∈ A) {B U : Ids m} (hB : B ⊆ A) (hU : U ⊆ A)
    (hn : n+1 ≤ x) (hm : m+1 ≤ x) (hb : b ≤ x) (S : Ids m) :
    queryCharge d r b x B e U S ≤ capTest x := by
  have h := (Rows.testId_spec hd (union_subset hB
    (show S ∩ U ⊆ A from inter_subset_right.trans hU)) he hr ht).2
  have hw := query_width hn hb
  have h' : n ≤ x := by omega
  apply Nat.add_le_add
  · apply le_trans h
    unfold distanceBudget arithmeticFee heavy move scratch
    dsimp only
    gcongr
  · apply Nat.mul_le_mul_right
    exact Nat.add_le_add (Tariff.table_bound d _ hn hm) (by gcongr;omega)

end LightEFTSpanners.NativeWeighted.Layers.Sampler
