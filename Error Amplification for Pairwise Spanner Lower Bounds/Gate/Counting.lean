import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card

/- Endpoint-count model for the k = 1 example. The graph interpretation
and the source of the numerical edge counts are in the accompanying note. -/
open Finset
open scoped Classical
namespace Gate
noncomputable section

def M (r : ℕ) := r^3 + r^2
def terminals (r : ℕ) := 2*r^2 + 2*r
def small (r : ℕ) := r^2 + 8*r
def full (r : ℕ) := M r + 4*terminals r

theorem counts {n : ℕ} (hn : 5 ≤ n) :
    let r := 4*n
    let p := M r / 2
    2*r^2 ≤ p ∧ p - 2*r^2 ≤ r^2*(r^2-1) ∧
    M r / (2*p) = 1 ∧ M r / (2*terminals r) = n ∧
    r / n = 4 ∧ r > 16 ∧ 2*n > 4 ∧
    full r = (r+1)*small r ∧ M r = (r+1)*r^2 := by
  intro r p
  have hr : 20 ≤ r := by unfold r; omega
  have rp : 0 < r := by omega
  have mp : 0 < M r := by unfold M; positivity
  have twice : 2*p = M r := by
    have u : M r = 2*(32*n^3+8*n^2) := by unfold M r; ring
    unfold p
    rw [u]
    omega
  have form : M r = (r+1)*r^2 := by unfold M; ring
  have lo : 2*r^2 ≤ p := by
    have b := Nat.mul_le_mul_right (r^2) (show 4 ≤ r+1 by omega)
    omega
  have hi : p ≤ r^2*(r^2-1) := by
    have upper : r+1 ≤ r^2-1 := by
      have big : r+2 ≤ r^2 := by nlinarith
      omega
    have b := Nat.mul_le_mul_right (r^2) upper
    rw [mul_comm (r^2)]
    omega
  refine ⟨lo,by omega,?_,?_,?_,by omega,by omega,?_,form⟩
  · rw [twice]; exact Nat.div_self mp
  · have b : M r = n*(2*terminals r) := by unfold M terminals r; ring
    rw [b,Nat.mul_div_cancel _ (by unfold terminals; positivity)]
  · exact Nat.mul_div_cancel 4 (by omega)
  · unfold full small M terminals; ring

/-- The last factor represents two parity sheets and both orientations. -/
abbrev Key (n : ℕ) := Fin ((4*n)^2) × Fin 4
abbrev Copies (n : ℕ) := Key n × Fin 4 × Fin n
abbrev Placement (n : ℕ) := Copies n → Fin 4 × Fin 4
abbrev Request (n : ℕ) := Key n ⊕ (Key n × Fin 4 × Fin 4)

variable {n : ℕ}
def shortSet (n : ℕ) : Finset (Request n) := univ.image Sum.inl
def longSet (f : Placement n) : Finset (Request n) :=
  univ.image (fun z : Copies n => Sum.inr (z.1, f z))
def distinctSet (f : Placement n) := shortSet n ∪ longSet f

theorem short_count (n : ℕ) : (shortSet n).card = (4*n)^2*4 := by
  unfold shortSet
  rw [card_image_of_injective _ Sum.inl_injective]
  simp [Key]

theorem collision (f : Placement n) (hn : 5 ≤ n) :
    (longSet f).card < Fintype.card (Copies n) ∧
    (distinctSet f).card ≤ 17*(shortSet n).card := by
  have np : 0 < n := by omega
  have long : (longSet f).card ≤ (4*n)^2*4*(4*4) := by
    have bound : longSet f ⊆ (univ : Finset (Key n × Fin 4 × Fin 4)).image Sum.inr := by
      intro q h
      obtain ⟨z,_,rfl⟩ := mem_image.mp h
      exact mem_image_of_mem _ (mem_univ _)
    exact (card_le_card bound).trans (card_image_le.trans (by simp [Key]))
  constructor
  · simp only [Copies,Key,Fintype.card_prod,Fintype.card_fin]
    apply long.trans_lt
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
  · apply (card_union_le _ _).trans
    rw [short_count]
    omega

def aligned (n : ℕ) : Placement n := fun z => (z.2.1,z.2.1)

theorem aligned_exact (hn : 5 ≤ n) :
    (distinctSet (aligned n)).card = 5*(shortSet n).card := by
  let g : Key n × Fin 4 → Request n := fun z => Sum.inr (z.1,z.2,z.2)
  have inj : Function.Injective g := by
    intro x y he
    have eq := Sum.inr.inj he
    obtain ⟨a,b⟩ := Prod.mk.inj eq
    exact Prod.ext a (Prod.mk.inj b).1
  have eq : longSet (aligned n) = univ.image g := by
    ext q
    constructor
    · intro h
      obtain ⟨z,_,rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨(z.1,z.2.1),mem_univ _,rfl⟩
    · intro h
      obtain ⟨z,_,rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨(z.1,z.2,⟨0,by omega⟩),mem_univ _,rfl⟩
  have dis : Disjoint (shortSet n) (univ.image g) := by
    apply disjoint_left.mpr
    intro y hy hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    obtain ⟨z,_,h⟩ := mem_image.mp hz
    contradiction
  unfold distinctSet
  rw [eq,card_union_of_disjoint dis,card_image_of_injective _ inj,short_count]
  simp only [card_univ,Fintype.card_prod,Key,Fintype.card_fin]
  ring

/-- No uniform e works at d=1/18 on the distinct request counts. -/
theorem failure (e : ℝ) (he : 0 < e) :
    ∃ n : ℕ, 5 ≤ n ∧
      (small (4*n) : ℝ) < e*full (4*n) ∧
      ∀ f : Placement n, (1/18:ℝ)*(distinctSet f).card < (shortSet n).card := by
  obtain ⟨m,hm⟩ := exists_nat_gt (1/e)
  let n := m+5
  have hn : 5 ≤ n := by unfold n; omega
  have np : 0 < n := by omega
  refine ⟨n,hn,?_,?_⟩
  · have elem : 1 < (m:ℝ)*e := (div_lt_iff₀ he).mp hm
    have up : (m:ℝ) ≤ ↑(4*n+1 : ℕ) := by exact_mod_cast (show m ≤ 4*n+1 by unfold n; omega)
    have big : 1 < e*↑(4*n+1 : ℕ) := by nlinarith
    have nz : 0 < (small (4*n) : ℝ) := by unfold small; positivity
    have eq : full (4*n) = (4*n+1)*small (4*n) := by unfold full M terminals small; ring
    rw [eq,Nat.cast_mul,← mul_assoc]
    exact lt_of_eq_of_lt (one_mul _).symm (mul_lt_mul_of_pos_right big nz)
  · intro f
    have b : ((distinctSet f).card : ℝ) ≤ 17*(shortSet n).card := by
      exact_mod_cast (collision f hn).2
    have nz : 0 < ((shortSet n).card : ℝ) := by rw [short_count]; positivity
    linarith
end
end Gate
