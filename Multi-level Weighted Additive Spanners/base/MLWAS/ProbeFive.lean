import MLWAS.Completion
namespace MLWAS.Continuous.Probe
open Finset
noncomputable section
open scoped Classical
open Pack
open Repair (hubBits)
variable {V : Type} [Fintype V] {G : Continuous.Graph V} {K H F : Edges V}
  {x y z : V} {e : Sym2 V} {d i : ℝ} {S : Finset V} {D : Trip G} {T : Finset (Trip G)}
  {q : ℕ}
variable {p : Move V} {J : Groups V}

variable {U : ℕ → Finset V} {R : ℕ → Edges V} {L : ℕ}

def width (V : Type) [Fintype V] := Nat.sqrt (Fintype.card V)+1
theorem width_pos (V : Type) [Fintype V] : 0 < width V := Nat.succ_pos _

def candidate (G : Graph V) (U : ℕ → Finset V) (i : ℕ) :=
  solveAt G (U i) (width V)
def seed (G : Graph V) (U : ℕ → Finset V) (i : ℕ) :=
  start G (U i) (width V)

omit [Fintype V] in
theorem early (f : ℕ → Edges V) (i : ℕ) :
    ∃ j ≤ i, ∀ k ≤ i, (f j).card ≤ (f k).card := by
  obtain ⟨j,m,b⟩ := exists_min_image (range (i+1)) (fun k => (f k).card)
    ⟨i,mem_range.mpr (Nat.lt_succ_self _)⟩
  exact ⟨j,Nat.le_of_lt_succ (mem_range.mp m),fun _ k => b _ (mem_range.mpr (Nat.lt_succ_of_le k))⟩

def best (f : ℕ → Edges V) (i : ℕ) := f (early f i).choose
omit [Fintype V] in
theorem prefix_cost (f : ℕ → Edges V) (L : ℕ) :
    cost L (rounding L (best f)) ≤ 4*cost L f := by
  let q := fun i => ((best f i).card:ℝ)
  have dec : Antitone q := fun i j h =>
    Nat.cast_le.mpr ((early f j).choose_spec.2 _ ((early f i).choose_spec.1.trans h))
  have b := weighted dec (fun i => Nat.cast_nonneg _) L
  unfold rounding
  apply (propagate_cost ..).trans
  apply (Nat.cast_le (α:=ℝ)).mp
  rw [Nat.cast_sum,Nat.cast_mul,Nat.cast_ofNat,cost,Nat.cast_sum]
  apply le_trans _ (b.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum (s:=range L) (g:=fun i => ((f i).card:ℝ)) (fun i _ =>
      Nat.cast_le.mpr ((early f i).choose_spec.2 _ le_rfl))) (by norm_num)))
  apply sum_le_sum
  intro i _
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact le_rfl

def output (G : Graph V) (U : ℕ → Finset V) (L : ℕ) :=
  rounding L (best (candidate G U))

theorem valid (G : Graph V) (nested : Antitone U) (L : ℕ) :
    Feasible (network G U nested) L (output G U L) := by
  apply round_valid
  intro i _
  let f := candidate G U
  let j := (early f i).choose
  have h : j ≤ i := (early f i).choose_spec.1
  have b := (solve_spec G (U j) (width_pos V)).1
  exact ⟨b.1,fun x hx y hy => b.2 x (nested h hx) y (nested h hy)⟩

def work (G : Graph V) (U : ℕ → Finset V) (L : ℕ) (R : ℕ → Edges V) (J : ℕ → Groups V) :=
  ∑ i ∈ range L, load (R i) (seed G U i) (J i)

theorem bill (G : Graph V) (U : ℕ → Finset V) (L : ℕ)
    (J : ℕ → Groups V) (sub : ∀ i < L, R i ⊆ G.E)
    (r : ∀ i < L, Routes G (U i) (R i) (seed G U i) (J i)) :
    cost L (output G U L) ≤ 4*(cost L (seed G U) + overhead G*work G U L R J) := by
  apply (prefix_cost ..).trans
  apply Nat.mul_le_mul_left
  unfold cost work
  rw [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  exact (solve_spec G (U i) (width_pos V)).2.2 _ (sub _ (mem_range.mp hi)) _ (r _ (mem_range.mp hi))

theorem budget (nested : Antitone U) (ok : Feasible (network G U nested) L R) :
    cost L (seed G U) + width V*(∑ i ∈ range L, (R i \ seed G U i).card)
      ≤ width V*cost L R := by
  unfold cost
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  exact (start_ok (G:=G) (S:=U i) (ok.1 i (mem_range.mp hi)) (width_pos V)).2.2

theorem profile (nested : Antitone U) (ok : Feasible (network G U nested) L R) :
    (cost L (output G U L):ℝ) ≤ 4*∑ i ∈ range L,
      min (2*(Pack.factor G:ℝ)*Fintype.card V*Real.sqrt (active G (U i)).card)
        (↑(width V*(R i).card + overhead G * (((R i).card-(forced G (U i)).card)*(U i).card)):ℝ) := by
  apply (Nat.cast_le (α:=ℝ) |>.mpr (prefix_cost ..)).trans
  rw [Nat.cast_mul,Nat.cast_ofNat,cost,Nat.cast_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply sum_le_sum
  intro i hi
  exact le_min (solve_spec G (U i) (width_pos V)).2.1
    (Nat.cast_le.mpr (residual_size (G:=G) (S:=U i) (ok.1 i (mem_range.mp hi)) (width_pos V)))

end
end MLWAS.Continuous.Probe

