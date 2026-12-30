import Contract61
set_option autoImplicit false
open Modular21 Periodic61 Hierarchy Hierarchy.Shortcut Fintype
open scoped Classical
noncomputable section
namespace Cyl
variable {l h m k t n : ℕ} (F : Alphabet l)


theorem order (hh : 0<h) (u : l+1≤m) (v : h+2≤m) (w : 2*h*l≤m) :
    card (Cyl.Nodes (wide u v) (2*h) m) ≤ m^C h := by
  have hm : 0<m := by omega
  simp only [Cyl.Nodes,Periodic61.Vertex,card_sum,card_prod,card_fun,card_fin]
  change (2*h*l+1)*(m^volume h)^(2*h)+(m+1) ≤ _
  rw [← pow_mul]
  have b := Nat.pow_pos (n:=volume h*(2*h)) hm
  calc
    _ ≤ (m+1)*m^(volume h*(2*h))+(m+1)*m^(volume h*(2*h)) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.le_mul_of_pos_right _ b)
    _ = (2*(m+1))*m^(volume h*(2*h)) := by ring
    _ ≤ m^2*m^(volume h*(2*h)) := Nat.mul_le_mul_right _ (by nlinarith)
    _ ≤ _ := by
      rw [← pow_add]
      apply Nat.pow_le_pow_right hm
      unfold C volume
      nlinarith [Nat.mul_le_mul_left h hh]

theorem exactSize (hh : 0<h) (hm : 4*h+2≤m) (hn : m^C h ≤ n) :
    ∃ G : Digraph (Fin n), Diameter G m ∧ size G ≤ n*m^(h^2) ∧
      ∀ H, TC H = TC G → ∀ D, AtMost H D → D*(2*(2*h-1)) < m → m^(4*h^3) ≤ size H := by
  let l := m/(2*h)
  have hk : 0<2*h := by omega
  have hl : 2≤l := (Nat.le_div_iff_mul_le hk).mpr (by omega)
  have w : 2*h*l≤m := Nat.mul_div_le m (2*h)
  have u : l+1≤m := by nlinarith
  have v : h+2≤m := by omega
  have pos : 0<m := by omega
  let F := wide u v
  have b := (order hh u v w).trans hn
  obtain ⟨ι⟩ : Nonempty (Cyl.Nodes F (2*h) m ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by rw [card_fin];exact b)
  have lab : card (Label F) = m^(h^2) := letters hl u v
  obtain ⟨a⟩ : Nonempty (Label F) := card_pos_iff.mp (lab.symm ▸ Nat.pow_pos pos)
  let x : Periodic61.Vertex F (2*h) := (⟨0,by omega⟩,fun _ => ⟨0,Nat.pow_pos pos⟩)
  refine ⟨_,Cyl.padded F w ι,?_,?_⟩
  · exact (extend_size ι _).trans ((out F hk hl a).trans (Nat.mul_le_mul b lab.le))
  intro H e D d z
  have small : D*(2*h-1)<2*h*l := by
    have j : m%(2*h)+2*h*l=m := Nat.mod_add_div _ _
    have s := Nat.mod_lt m hk
    rw [mul_left_comm] at z
    omega
  apply le_trans _ (preserve F x hl ι H e d small)
  rw [lab]
  change m^(4*h^3) ≤ (m^volume h*m^(h^2))^(2*h)
  rw [← pow_add,← pow_mul]
  apply Nat.pow_le_pow_right pos
  unfold volume
  nlinarith
end Cyl
end
