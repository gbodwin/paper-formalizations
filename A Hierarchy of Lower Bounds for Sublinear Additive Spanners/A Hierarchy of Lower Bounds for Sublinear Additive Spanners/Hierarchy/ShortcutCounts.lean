import Hierarchy.Extend
set_option autoImplicit false
namespace Hierarchy.Shortcut
open Fintype Geometry
open scoped Classical
noncomputable section

def C (h : ℕ) := 2*h^3+12*h^2
abbrev A (h m : ℕ) := Label h (m^h)
abbrev B (h m : ℕ) := Seed h (m^h)
abbrev X (h m : ℕ) := Geometry.Field h (m^h) m
abbrev Nodes (h m : ℕ) := Vertex (X h m) h m
abbrev Queries (h m : ℕ) := Request (B h m) (A h m) h

theorem labels (h m : ℕ) : card (A h m) = m^(h^2) := by
  simp [A, Label, ← pow_mul, pow_two]

theorem requests (h m : ℕ) (hm : 0 < m) :
    m^(4*h^3) ≤ card (Queries h m) := by
  simp only [Queries, Request, B, card_fun, card_prod, card_fin, card_bool]
  rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_mul]
  apply Nat.pow_le_pow_right hm
  nlinarith [show 0 ≤ 2*h^2 by omega]

theorem nodes {h m : ℕ} (hh : 0 < h) (hm : 2*h+1 ≤ m) : card (Nodes h m) ≤ m^C h := by
  have hm' : 0 < m := by omega
  have he : m+1 ≤ m^2 := by nlinarith
  have hx : card (X h m) ≤ m^(2*(2*h+1)+1+h*(2*h+2)) := by
    have eq : card (X h m) = (m+1)^(2*h+1)*(2*h+1)*(m^h)^(2*h+2) := by
      simp only [X, Geometry.Field, Box, Axis, card_prod, card_fun, card_fin, card_bool,
        mul_pow, pow_add, pow_one]
      ring
    rw [eq, pow_add m _ (h*(2*h+2)), pow_add m _ 1, pow_one, pow_mul, pow_mul m h]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_left he _) hm)
  rw [show card (Nodes h m) = (m+1)*card (X h m)^h by simp [Nodes, Vertex]]
  apply le_trans (Nat.mul_le_mul he (Nat.pow_le_pow_left hx h))
  rw [← pow_mul, ← pow_add]
  apply Nat.pow_le_pow_right hm'
  unfold C
  nlinarith

theorem finite {h m n : ℕ} (hh : 0 < h) (hm : 2*h+1 ≤ m) (hn : m^C h ≤ n) :
    ∃ G : Digraph (Fin n), Diameter G m ∧ size G ≤ n*m^(h^2) ∧
      ∀ H, TC H = TC G → ∀ D, AtMost H D → D*(2*h-1) < m → m^(4*h^3) ≤ size H := by
  have hmp : 0 < m := by omega
  have hm' : 0 < m^h := by positivity
  let F := frame (Function.Embedding.refl (A h m)) m hm'
  let v : X h m := origin h m hm'
  have : Nonempty (Nodes h m) := ⟨(⟨0,by omega⟩,fun _ => v)⟩
  let s : B h m := (fun _ => ⟨0,hm'⟩,⟨0,by positivity⟩)
  let q : Queries h m := fun _ => (s, fun _ _ => ⟨0,hm'⟩)
  have hl := (nodes hh hm).trans hn
  obtain ⟨i⟩ : Nonempty (Nodes h m ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by rw [card_fin]; exact hl)
  refine ⟨extend i (edge hh F), padded hh F i q, ?_, ?_⟩
  · apply le_trans (extend_size i _)
    apply le_trans (sparse hh F)
    exact Nat.mul_le_mul hl (labels h m).le
  · intro H same D diam small
    obtain ⟨e,g⟩ := reduce i same diam
    exact (requests h m hmp).trans ((shortcut_bound hh F e g small).trans (project_size i H))

end
end Hierarchy.Shortcut
