import Hierarchy.Asymmetric
import Hierarchy.ProductGirth
set_option autoImplicit false
namespace Hierarchy.High
open scoped Classical
open Upper Fintype Filter
noncomputable section
variable {γ h m r k : ℕ}

/-- A degree-form Girth Conjecture. Integer C encodes the reciprocal
of the implied positive constant. Forests are allowed by the girth
inequality, but the growing degree requirement excludes them. -/
def Conjecture (γ : ℕ) :=
  ∃ C : ℕ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n),
    ↑(2*γ+2 : ℕ) ≤ G.egirth ∧ ∀ x, n ≤ (C*G.degree x)^γ

def left (γ h : ℕ) := h*γ+1
def right (h : ℕ) := h+1
def demand (γ h k : ℕ) := (γ+1)*2^k*h
def width (γ h : ℕ) : ℕ → ℕ
  | 0 => left γ h + right h
  | k+1 => 2*(width γ h k + 3)
def cost (γ h : ℕ) : ℕ → ℕ
  | 0 => left γ h
  | k+1 => cost γ h k + width γ h k + 4

theorem enough (gc : Conjecture γ) (h : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∃ G : Graph (Fin (m^left γ h)), Girth G γ ∧
      ∀ x, 4*((γ+1)*m^h)+2*γ+1 ≤ (nbr G Finset.univ x).card := by
  obtain ⟨C,hc,H⟩ := gc
  obtain ⟨N,hN⟩ := eventually_atTop.mp H
  let D := 4*(γ+1)+2*γ+1
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop ((C*D)^γ)] with m hn hm
  have hm' : 0 < m := by omega
  have hp : 0 < m^h := by positivity
  obtain ⟨G,g,deg⟩ := hN (m^left γ h) (hn.trans (Nat.le_self_pow
    (by unfold left;omega) m))
  refine ⟨input G,le_trans (by exact_mod_cast (show 2*γ+1 ≤ 2*γ+2 by omega)) g,?_⟩
  intro x
  have eq : (nbr (input G) Finset.univ x).card = G.degree x := by
    rw [← G.card_neighborFinset_eq_degree]
    apply congrArg Finset.card
    ext y
    rw [nbr,Finset.mem_filter,G.mem_neighborFinset]
    exact and_iff_right (Finset.mem_univ _)
  rw [eq]
  by_contra! e
  have hd : G.degree x ≤ D*m^h := by
    unfold D
    linarith [Nat.mul_le_mul_left (2*γ+1) hp]
  have l := (deg x).trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left C hd) γ)
  rw [left,pow_succ,pow_mul,← mul_assoc,mul_pow,mul_comm ((C*D)^γ)] at l
  exact (Nat.mul_lt_mul_of_pos_left hm (by positivity : 0 < (m^h)^γ)).not_ge l

theorem initial (hg : 0 < γ) (gc : Conjecture γ) (h r : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∃ (P Q V : Type) (_ : Fintype P) (_ : Fintype Q) (_ : Fintype V)
      (B : Block P Q V γ 1), Girth (B.masked (fun _ => True)) γ ∧
      card P ≤ m^cost γ h 0 ∧ card V ≤ m^cost γ h 0 ∧ m^demand γ h 0 ≤ card Q ∧
      Nonempty (Track B.ask (Thin.Seed (width γ h 0) m) (Thin.Field (width γ h 0) m (r+1)) (r+1)) := by
  filter_upwards [enough gc h,eventually_ge_atTop (γ+1)] with m H hm
  have hp : 0 < m := by omega
  obtain ⟨G,g,d⟩ := H
  let V := Fin (m^left γ h)
  have hn : 0 < card V := by rw [card_fin];positivity
  obtain ⟨c,B,l,u,i,p⟩ := colored g hg hn d
  have bound : m^demand γ h 0 ≤ B.card := by
    rw [mul_pow,mul_comm ((γ+1)^(γ+1))] at l
    rw [demand,pow_zero,mul_one,mul_comm,pow_mul]
    exact Nat.le_of_mul_le_mul_right l (by positivity)
  have ne := Finset.card_pos.mp ((by positivity : 0 < m^demand γ h 0).trans_le bound)
  let T : Coherent G c B := ⟨g,hg,ne,i,p⟩
  have eq : card V = m^cost γ h 0 := by simp [V,cost]
  refine ⟨V,B,V,inferInstance,inferInstance,inferInstance,T.base,T.high,eq.le,eq.le,
    by rwa [card_coe],?_⟩
  let : DecidableEq V := fun a b => Classical.propDecidable (a=b)
  have hr : (B.image lastV).card ≤ m^right h := by
    rw [right,pow_succ']
    exact u.trans (Nat.mul_le_mul_right _ hm)
  exact Thin.tracks T.base.ask (B.image lastV)
    (fun q => Finset.mem_image_of_mem lastV q.property) hp (a := left γ h)
    (by rw [card_fin]) hr _
end
end Hierarchy.High
