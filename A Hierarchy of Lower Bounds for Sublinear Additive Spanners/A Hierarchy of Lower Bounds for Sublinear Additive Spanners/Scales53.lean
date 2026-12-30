import Accuracy211
import Hierarchy.HighTheorem
set_option autoImplicit false
namespace Hierarchy.High
open scoped Classical
open Upper Fintype Filter
noncomputable section
variable {γ k : ℕ}

/-- All scale requirements are bounded by a single polynomial, whose
degree is independent of the chosen scale and of the final graph order. -/
def need (γ h : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => max (need γ h k) (max (2*width γ h k+2) (k+3))

theorem uniform_initial (hg : 0 < γ) (gc : Conjecture γ) (h : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ r : ℕ, ∃ (P Q V : Type) (_ : Fintype P) (_ : Fintype Q) (_ : Fintype V)
      (B : Block P Q V γ 1), Girth (B.masked (fun _ => True)) γ ∧
      card P ≤ m^cost γ h 0 ∧ card V ≤ m^cost γ h 0 ∧ m^demand γ h 0 ≤ card Q ∧
      Nonempty (Track B.ask (Thin.Seed (width γ h 0) m) (Thin.Field (width γ h 0) m (r+1)) (r+1)) := by
  filter_upwards [enough gc h,eventually_ge_atTop (γ+1)] with m H hm
  intro r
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

theorem uniform_family (hg : 0 < γ) (gc : Conjecture γ) (h k : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ r : ℕ, 2*γ+2 ≤ r → (r+2)^need γ h k ≤ m →
      ∃ (P Q V : Type) (_ : Fintype P) (_ : Fintype Q) (_ : Fintype V)
      (B : Block P Q V (len γ r k) (r^k)), Girth (B.masked (fun _ => True)) γ ∧
      card P ≤ m^cost γ h k ∧ card V ≤ m^cost γ h k ∧ m^demand γ h k ≤ card Q ∧
      Nonempty (Track B.ask (Thin.Seed (width γ h k) m) (Thin.Field (width γ h k) m (r+1)) (r+1)) := by
  induction k with
  | zero =>
    filter_upwards [uniform_initial hg gc h] with m b
    intro r _ _
    rw [show len γ r 0 = γ by simp [len],pow_zero]
    exact b r
  | succ k ih =>
    filter_upwards [ih] with m u
    intro r hr large
    have step (j : ℕ) (hj : j ≤ need γ h (k+1)) : (r+2)^j ≤ m :=
      (Nat.pow_le_pow_right (by omega) hj).trans large
    have H := u r hr (step _ (by rw [need];omega))
    have hs := step (2*width γ h k+2) (by rw [need];omega)
    have ht : (r+2)*(r*r^k+3) ≤ m := by
      apply le_trans _ (step (k+3) (by rw [need];omega))
      rw [pow_succ' (r+2) (k+2)]
      apply Nat.mul_le_mul_left
      have g : r*r^k ≤ (r+2)^(k+1) := by
        rw [← pow_succ']; exact Nat.pow_le_pow_left (by omega) _
      have a : 1 ≤ (r+2)^(k+1) := Nat.one_le_pow _ _ (by omega)
      rw [pow_succ' (r+2) (k+1)]
      nlinarith
    have hm : 0 < m := lt_of_lt_of_le (by positivity) hs
    obtain ⟨P,Q,V,fp,fq,fv,B,g,cp,cv,cq,⟨F⟩⟩ := H
    let X := Thin.Field (width γ h k) m (r+1)
    let S := Thin.Seed (width γ h k) m
    let W := Product.Node P V X r (r^k)
    have hx : card X ≤ m^(width γ h k+3) := Thin.field_bound hs
    have hr' : 0 < r := by omega
    have hl : 2*γ+2 ≤ r*r^k := hr.trans (Nat.le_mul_of_pos_right _ (by positivity))
    have hp : 0 < r*r^k := by omega
    rw [← len_step, pow_succ' r k]
    let C := Product.build B F hp
    refine ⟨X,S × Q,W,inferInstance,inferInstance,inferInstance,C,product_high g F hp hl,
      ?_,node_bound hm ht cp cv hx,?_,?_⟩
    · apply hx.trans
      rw [cost]; exact Nat.pow_le_pow_right hm (by omega)
    · rw [dem_step,pow_add,card_prod]
      apply Nat.mul_le_mul _ cq
      rw [Thin.seed_card]
      exact (Nat.pow_le_pow_right hm (wide γ h k)).trans (Nat.le_mul_of_pos_right _ (by positivity))
    · rw [width,two_mul]
      exact Thin.tracks C.ask Finset.univ (fun _ => Finset.mem_univ _) hm hx
        (by rw [Finset.card_univ];exact hx) _

theorem uniform_order (hg : 0 < γ) (gc : Conjecture γ)
    {α : ℝ} (hα : α < 1+1/(den γ k:ℝ)) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 2*γ+2 ≤ r → (r:ℝ)+2 ≤ (n:ℝ)^η →
      ∀ f : ℕ → ℝ, f (len γ r k) < ((len γ r k+2*r^k:ℕ):ℝ) →
      ∀ s, Oracle (Fin n) γ f s → (n:ℝ)^α ≤ s := by
  obtain ⟨h,hh,hb⟩ := choose hg hα
  obtain ⟨N,hN⟩ := eventually_atTop.mp (uniform_family hg gc h k)
  have ha : 0 < need γ h k := by cases k <;> rw [need] <;> omega
  obtain ⟨η,hη,E⟩ := round_scale (cost_pos γ h k) (show 0 < demand γ h k by
    unfold demand; positivity) ha hb
  refine ⟨η,hη,?_⟩
  filter_upwards [E,(power_growth hη).eventually (eventually_ge_atTop ((N:ℝ)+1))] with n e a
  obtain ⟨m,cap,large,u⟩ := e
  have hm := (Nat.le_self_pow ha.ne' (N+1)).trans (u (N+1) (by push_cast;exact a))
  intro r hr hsmall
  obtain ⟨P,Q,V,fp,fq,fv,B,g,_,c,l,_⟩ := hN m (by omega) r hr (u (r+2) (by push_cast; exact hsmall))
  have hp : 0 < m := by omega
  have hn : Nonempty Q := card_pos_iff.mp (lt_of_lt_of_le (by positivity) l)
  have : Nonempty V := ⟨B.atPort (Classical.choice hn) false⟩
  obtain ⟨ι⟩ : Nonempty (V ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by rw [card_fin]; exact c.trans cap)
  intro f hf s O
  exact large.trans (by exact_mod_cast l.trans (lower_bits B g ι O hf))

/-- Introductory distance assertion at a growing construction scale, for
the high-girth family. Depth k is K minus one. -/
theorem at_scale (hg : 0 < γ) (gc : Conjecture γ) (hk : 0 < k)
    {α c : ℝ} (hα : α < 1+1/(den γ k:ℝ)) (hc : c < 2/(k:ℝ)^power (k+1))
    {r : ℕ → ℕ} (hs : Source.Slow (fun n => r n)) (hr : Tendsto r atTop atTop) :
    ∀ᶠ n : ℕ in atTop, ∀ f : ℕ → ℝ,
      f (len γ (r n) k) ≤ (len γ (r n) k:ℝ) + c*(len γ (r n) k:ℝ)^power (k+1) →
      ∀ s, Oracle (Fin n) γ f s → (n:ℝ)^α ≤ s := by
  obtain ⟨η,hη,h⟩ := uniform_order hg gc hα
  filter_upwards [h,hs.room hη,hr.eventually (threshold γ hk hc),
    hr.eventually (eventually_ge_atTop (2*γ+2))] with n v a b l
  intro f hf
  apply v _ l a f
  push_cast
  linarith
end
end Hierarchy.High
