import Hyperplanes
namespace Better.Noise
open Finset Ties Balls
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {x y z : V} {n m a b : ℕ}

def word (w : Walk (arcs G) x y n) : Fin n → Sym2 V :=
  fun i => s(w.atV i.val,w.atV (i.val+1))

noncomputable def energy (g : Sym2 V → ℝ) (w : Walk (arcs G) x y n) :=
  ∑ i ∈ range n, g s(w.atV i,w.atV (i+1))

theorem energy_eq (g : Sym2 V → ℝ) (w : Walk (arcs G) x y n) :
    energy g w = charge (word w) g := by
  unfold energy charge
  rw [← Fin.sum_univ_eq_sum_range,LinearMap.sum_apply]
  rfl

theorem energy_rev (g : Sym2 V → ℝ) (w : Walk (arcs G) x y n) (sy : Symm (arcs G)) :
    energy g (w.rev sy) = energy g w := by
  unfold energy
  rw [← sum_range_reflect (fun i => g s(w.atV i,w.atV (i+1))) n]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  simp only [Walk.rev,show n-(i+1)=n-1-i by omega,show n-1-i+1=n-i by omega]
  rw [Sym2.eq_swap]

theorem energy_join (g : Sym2 V → ℝ) (w : Walk (arcs G) x y a) (v : Walk (arcs G) y z b) :
    energy g (w.join v) = energy g w + energy g v := by
  have pre (i : ℕ) (hi : i ≤ a) : (w.join v).atV i = w.atV i := by
    rcases hi.eq_or_lt with rfl|lt
    · simp [Walk.join,w.last,v.first]
    simp [Walk.join,lt]
  have post (i : ℕ) : (w.join v).atV (a+i) = v.atV i := by simp [Walk.join]
  unfold energy
  rw [sum_range_add]
  congr 1
  · apply sum_congr rfl
    intro i h
    have := mem_range.mp h
    rw [pre i (by omega),pre (i+1) (by omega)]
  apply sum_congr rfl
  intro i _
  rw [post,Nat.add_assoc,post]

theorem energy_split (g : Sym2 V → ℝ) (w : Walk (arcs G) x y n) {i j : ℕ} (ij : i ≤ j) (jn : j ≤ n) :
    energy g w = energy g (w.pre i (ij.trans jn)) + energy g (w.portion i j ij jn) + energy g (w.post j jn) := by
  let f := fun k => g s(w.atV k,w.atV (k+1))
  have a := sum_range_add f i (j-i)
  have b := sum_range_add f j (n-j)
  rw [Nat.add_sub_of_le ij] at a
  rw [Nat.add_sub_of_le jn] at b
  change (∑ k ∈ range n, f k) = _
  rw [b,a]
  simp only [energy,f,Walk.pre,Walk.portion,Walk.post,Nat.add_assoc]

noncomputable def weight (δ : ℝ) (U : Sym2 V → ℝ) := fun e => 1 + δ*U e

theorem expand (δ : ℝ) (U : Sym2 V → ℝ) (w : Walk (arcs G) x y n) :
    energy (weight δ U) w = n + δ*energy U w := by
  simp [energy,weight,sum_add_distrib,mul_sum]

theorem visible (w v : Walk (arcs G) x y n)
    (eq : charge (word w) = charge (word v)) : toll w = toll v := by
  let g : Sym2 V → ℝ := Sym2.lift ⟨fun a b => ↑(mark a+mark b),fun a b => by simp [add_comm]⟩
  have aux (u : Walk (arcs G) x y n) : energy g u = (toll u:ℝ) := by
    simp only [energy,g,Sym2.lift_mk,toll,Nat.cast_sum]
  have same : energy g w = energy g v := by rw [energy_eq,energy_eq,eq]
  rw [aux,aux] at same
  exact_mod_cast same
end Better.Noise
