import VFTEmulators.PolicyFive

namespace VFTEmulators.Policy
open Finset
open scoped Classical ENNReal
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {d f : ℕ}

open VFTEmulators.Stream
local notation "N" => Fintype.card V
omit [DecidableEq V] [Fintype V] in
theorem keep_all (Y : Live.Input V) {k : ℕ} (hk : 0 < k) (f : ℕ) :
    Emulator Y.G Y.G (undirected Y.W) f (2*k-1) := by
  apply of_edges (by omega)
  intro F _ x y hx hy g
  have one : (1:ℝ≥0∞) ≤ (↑(2*k-1 : ℕ)) := by exact_mod_cast (by omega : 1 ≤ 2*k-1)
  exact ((edge _ hx hy g).trans (edge _ hx hy g)).trans (le_mul_of_one_le_left zero_le one)

omit [DecidableEq V] in
theorem big_rate (Y : Live.Input V) {k : ℕ} (large : N < k) (hf : 0 < f) :
    Inter.Rate N (2*k*f) k Y.G.card := by
  apply Or.inl
  have pk : 0 < k := by omega
  have fac : 0 < Inter.factor k := by unfold Inter.factor;positivity
  have ge : N ≤ 2*k*f := by nlinarith
  exact (Dual.graph_order Y.G).trans ((Nat.mul_le_mul_left N ge).trans
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega : 0 < 4*Inter.factor k))))

def adapt (Y : Live.Input V) (f k : ℕ) (z : Fair V (min k N)) : Graph V × ℕ :=
  let j := min k N
  let D := speed N f j
  let q := shortQuery D (32*j*D) (Stream.pack V j z)
  if k ≤ N then ((charge Y f q).1.2,fullCost Y f q + 1)
  else (Y.G,1+N*N)

open scoped Live
theorem all_k (Y : Live.Input V) {k : ℕ} (hf : 0 < f) (pk : 0 < k) :
    let Ω := Fair V (min k N)
    let out := adapt Y f k
    (∀ z : Ω, (out z).2 ≤ worst N f (min k N)+1+N*N ∧
      Emulator Y.G (out z).1 (undirected Y.W) f (2*k-1)) ∧
    ∃ E : Finset Ω, (N+1)^7*E.card ≤ 2*Fintype.card Ω ∧
      ∀ z ∉ E, Inter.Rate N (2*k*f) k (out z).1.card := by
  by_cases h : k ≤ N
  · dsimp only [adapt]
    rw [min_eq_left h]
    simp only [ite_eq_left h]
    obtain ⟨good,E,rare,small⟩ := bounded_time Y hf pk h
    refine ⟨fun z => ⟨?_,(good z).2⟩,E,rare,fun z m => (small z m).2⟩
    exact (Nat.add_le_add_right (good z).1 _).trans (Nat.le_add_right ..)
  simp only [adapt,ite_eq_right h]
  exact ⟨fun _ => ⟨by omega,keep_all Y pk f⟩,∅,by simp,fun _ _ => big_rate Y (by omega) hf⟩

end
end VFTEmulators.Policy
