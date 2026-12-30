import Code211
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)

namespace Steiner
open Fintype
variable {n m : ℕ} {W U : Type}

def answers (C : Code n m) (x y : Fin n) (i : ℕ) :=
  ∃ L, Goes C.1 (.inl x) (.inl y) L ∧ (L.map (tick C)).sum=i
def ask (C : Code n m) (x y : Fin n) :=
  if h : ∃ i, answers C x y i then some ((Nat.find h:ℝ)/scale m) else none

variable {G : Graph (Fin n)} {H : Net n m} {f : ℕ → ℝ} (a : Approximates G H f) (hn : 0<n)

include a in
theorem low (x y : Fin n) {r : ℝ} (e : ask (code H hn) x y=some r) :
    ∃ d, Walk G.adj x y d ∧ (d:ℝ)≤r := by
  unfold ask at e
  split at e
  · rename_i h
    obtain rfl := Option.some.inj e
    obtain ⟨L,p,k⟩ := Nat.find_spec h
    have w := p.map (back H)
    change Goes (back H ∘ (label H hn ∘ H.edge)) (H.port x) (H.port y) L at w
    rw [incident] at w
    obtain ⟨j,g,b⟩ := a.lower _ _ _ w
    obtain ⟨u,rfl⟩ := toMathlib (G:=G.simple) g
    have sh := (shortest_iff (G:=G)).mpr ⟨⟨u⟩,rfl⟩
    have c := SimpleGraph.dist_le u.bypass
    have d := c.trans (SimpleGraph.Walk.bypass_isPath u).length_lt.le
    rw [card_fin] at d
    have z := le_min (by exact_mod_cast d : (G.simple.dist x y:ℝ)≤n)
      ((by exact_mod_cast SimpleGraph.dist_le u : (G.simple.dist x y:ℝ)≤u.length).trans b)
    refine ⟨_,sh.1,?_⟩
    rw [← k,le_div_iff₀ (by unfold scale;positivity),mul_comm]
    exact (mul_le_mul_of_nonneg_left z (Nat.cast_nonneg _)).trans (sumBounds H hn L).1
  contradiction

include a in
theorem high (hn : 0<n) (x y : Fin n) (d : ℕ) (p : Shortest G x y d) :
    ∃ r, ask (code H hn) x y=some r ∧ r≤f d+1 := by
  obtain ⟨L,w,k⟩ := a.upper x y d p
  obtain ⟨R,u,v,j⟩ := pruneDarts (price H) (fun _ => H.pos _) w
  have b := u.map (label H hn)
  rw [terminal,terminal] at b
  have ok : answers (code H hn) x y (R.map (tick (code H hn))).sum := ⟨R,b,rfl⟩
  have h : ∃ i, answers (code H hn) x y i := ⟨_,ok⟩
  rw [ask,dite_eq_left h]
  refine ⟨_,rfl,?_⟩
  have s : R.length ≤ scale m := v.length_le_card.trans (by simp [Dart,scale];omega)
  have g := (by exact_mod_cast Nat.find_min' h ok :
    (Nat.find h:ℝ)≤(R.map (tick (code H hn))).sum).trans (sumBounds H hn R).2
  rw [div_le_iff₀ (by unfold scale;positivity),mul_comm, mul_add,mul_one]
  exact g.trans (add_le_add (mul_le_mul_of_nonneg_left (j.trans k) (Nat.cast_nonneg _))
    (by exact_mod_cast s))

end Steiner
end Tower
end
