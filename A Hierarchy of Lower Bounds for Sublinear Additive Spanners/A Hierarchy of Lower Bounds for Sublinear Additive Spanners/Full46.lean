import OriginalHop
set_option autoImplicit false
open Modular21 Periodic61 Finset
open scoped Classical
noncomputable section
namespace Radix
variable {l h m k t : ℕ}

open Hierarchy Hierarchy.Hop Filter

theorem off {V : Type} {G : Weighted V} {H : Finset (V × V)} {x y : V} {n m : ℕ}
    (t : G.Hops H x y n m) (z : m=0) : x=y := by
  induction t with
  | nil => rfl
  | join _ _ u v => exact (u (by omega)).trans (v (by omega))
  | _ => omega

theorem full46 {α : ℝ} (hα : α < exponent (k+1)) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop, ∀ ε : ℝ, 0 < ε →
      1/ε+2 ≤ (n:ℝ)^η → ∃ G : Weighted (Fin n), ∀ H β,
        ((Finset.card H):ℝ) ≤ (n:ℝ)^α → G.Hopset H β ε →
        (1/(4*(2*(k:ℝ)+1)*((2:ℝ)^k*ε)))^(k+1) < ((2*(k+1)+1:ℕ):ℝ)*β := by
  obtain ⟨η,hη,ev⟩ := theorem46 hα
  refine ⟨η,hη,?_⟩
  filter_upwards [ev,eventually_ge_atTop (2:ℕ)] with n hn hn'
  intro ε he hu
  by_cases low : (2*(k:ℝ)+1)*((2:ℝ)^k*ε) ≤ 1/2
  · exact hn ε he low hu
  let G : Weighted (Fin n) := ⟨fun x y => x.val+1=y.val,Fin.val,fun _ _ h => h.le⟩
  refine ⟨G,?_⟩
  intro H β _ t
  let x : Fin n := ⟨0,by omega⟩
  let y : Fin n := ⟨1,by omega⟩
  have s : G.Shortest x y 0 := ⟨.up rfl,fun _ _ => by unfold Weighted.cost;omega⟩
  obtain ⟨_,m,p,h,_⟩ := t x y 0 s
  have g : 0<m := Nat.pos_of_ne_zero fun a => (show x≠y by simp [x,y]) (off p a)
  have b : 1 ≤ (β:ℝ) := by exact_mod_cast g.trans_le h
  have a : 1/(4*(2*(k:ℝ)+1)*(2^k*ε)) ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  apply (pow_le_one₀ (by positivity) a).trans_lt
  have z : (1:ℝ) < ((2*(k+1)+1:ℕ):ℝ) := by exact_mod_cast (show 1<2*(k+1)+1 by omega)
  exact z.trans_le (le_mul_of_one_le_right (by positivity) b)
end Radix
end
