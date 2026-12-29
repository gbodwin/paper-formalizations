import UniqueShortestPaths.Completion
import UniqueShortestPaths.Segments

/-! Integer witnesses for §4.2. Approximate the identity on a finite list
of positive reals by a rational-valued additive functional, preserving
all integer linear relations simultaneously. Clear denominators. -/
noncomputable section
namespace UniqueShortestPaths
open Finset
open scoped Classical

theorem rational_positive {J : Type*} [Finite J] (y : J → ℝ) (hy : ∀ i, 0 < y i) :
    ∃ g : ℝ →ₗ[ℚ] ℚ, ∀ i, 0 < g (y i) := by
  let B := Module.Basis.ofVectorSpaceIndex ℚ ℝ
  let b : Module.Basis B ℚ ℝ := Module.Basis.ofVectorSpace ℚ ℝ
  let S (i : J) := {z : B → ℝ | 0 < b.constr ℚ z (y i)}
  have ho : IsOpen (⋂ i, S i) := by
    apply isOpen_iInter_of_finite
    intro i
    apply isOpen_lt continuous_const
    simp only [Module.Basis.constr_apply,Finsupp.sum,Rat.smul_def]
    exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)
  have he : b.constr ℚ (fun j => b j) = LinearMap.id := b.ext fun j => b.constr_basis _ _ j
  have hn : (⋂ i, S i).Nonempty :=
    ⟨fun j => b j,Set.mem_iInter.mpr fun i => by change 0 < b.constr ℚ (fun j => b j) (y i); rw [he]; exact hy i⟩
  have hd : DenseRange (Pi.map fun _ : B => (Rat.cast : ℚ → ℝ)) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  obtain ⟨z,hz⟩ := hd.exists_mem_open ho hn
  refine ⟨b.constr ℚ z,fun i => ?_⟩
  have h := Set.mem_iInter.mp hz i
  change 0 < b.constr ℚ (Pi.map (fun _ : B => (Rat.cast : ℚ → ℝ)) z) (y i) at h
  have eq : (↑(b.constr ℚ z (y i)) : ℝ) =
      b.constr ℚ (Pi.map (fun _ : B => (Rat.cast : ℚ → ℝ)) z) (y i) := by
    simp [Module.Basis.constr_apply,Finsupp.sum,Rat.smul_def,Pi.map]
  exact_mod_cast (show (0 : ℝ) < ↑(b.constr ℚ z (y i)) by rw [eq]; exact h)

variable {I V : Type*}

theorem clear_positive [Fintype I] (y : I → ℝ) (hy : ∀ i, 0 ≤ y i) :
    ∃ (g : ℝ →+ ℝ) (n : I → ℕ), (∀ i, g (y i) = n i) ∧ ∀ i, 0 < y i → 0 < n i := by
  obtain ⟨f,hf⟩ := rational_positive (fun j : {i // 0 < y i} => y j.val) (fun j => j.property)
  have pos (i : I) (hi : 0 < y i) : 0 < f (y i) := hf ⟨i,hi⟩
  have hn (i : I) : 0 ≤ f (y i) := by
    rcases (hy i).eq_or_lt with h|h
    · rw [← h,map_zero]
    exact (pos i h).le
  let d i := (f (y i)).den
  let D := ∏ i, d i
  let g : ℝ →+ ℝ := {
    toFun x := (D : ℝ) * (f x : ℝ)
    map_zero' := by simp
    map_add' := by intros; simp [mul_add] }
  let n i := (∏ j ∈ univ.erase i, d j) * (f (y i)).num.toNat
  have he (i : I) : g (y i) = n i := by
    have eq : ((D : ℚ) * f (y i)) = (n i : ℚ) := by
      unfold D n
      rw [← prod_erase_mul univ d (mem_univ i),Nat.cast_mul,mul_assoc,
        show (d i : ℚ) * f (y i) = _ from Rat.den_mul_eq_num _,Nat.cast_mul]
      congr 1
      exact_mod_cast (Int.toNat_of_nonneg (Rat.num_nonneg.mpr (hn i))).symm
    change (D : ℝ) * (f (y i) : ℝ) = (n i : ℝ)
    simpa using congrArg (Rat.cast : ℚ → ℝ) eq
  refine ⟨g,n,he,fun i h => ?_⟩
  have hD : 0 < D := prod_pos fun j _ => Rat.den_pos _
  have hh : 0 < (n i : ℝ) := by
    rw [← he]
    exact mul_pos (by exact_mod_cast hD : (0 : ℝ) < D) (by exact_mod_cast pos i h)
  exact_mod_cast hh

theorem flow_additive (g : ℝ →+ ℝ) (x : ℝ) (p : Path V) (e : Arc V) :
    g (x * p.flow e) = g x * p.flow e := by
  induction p with
  | last => simp [Path.flow]
  | step a p ih =>
    simp only [Path.flow, Pi.add_apply, mul_add,map_add,ih,edge_apply]
    split <;> simp

theorem integral_comparison [Fintype V] [Fintype I] {P : I → Path V}
    (hs : ∀ i, (P i).Simple) (hn : ¬ Strong P) :
    ∃ n : Rows P → ℕ, (∃ i, 0 < n i) ∧ ∑ i, (n i : ℝ) • matrix P i = 0 := by
  have hc : Certificate (matrix P) :=
    Classical.byContradiction fun h => hn (feasible_strong hs ((gordan _).mpr h))
  obtain ⟨y,hy,hp,hz⟩ := hc
  obtain ⟨g,n,he,hpos⟩ := clear_positive y hp
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hy
  refine ⟨n,⟨i,hpos i (lt_of_le_of_ne (hp i) (Ne.symm hi))⟩,?_⟩
  funext e
  have eq := congrArg (fun f : Vector V => g (f e)) hz
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,Pi.zero_apply,map_zero,map_sum] at eq
  rw [Finset.sum_apply,Pi.zero_apply,← eq]
  apply sum_congr rfl
  intro j _
  rw [Pi.smul_apply,smul_eq_mul,← he]
  cases j <;> simp [matrix,mul_sub,flow_additive]

end UniqueShortestPaths
