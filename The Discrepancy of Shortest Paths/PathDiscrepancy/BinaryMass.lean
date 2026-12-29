import PathDiscrepancy.BinaryWalks

/-! The positive columns u give (J+H)/2 for the choices on page 32.
Also record the actual membership statement for the complementary columns v. -/
namespace PathDiscrepancy.Hadamard
open Finset Ordered Drawing
variable {n : ℕ} {H : ℕ → ℕ → Bool}

def keep (n : ℕ) := (range n).image (fun j => col j true)

theorem kept (n : ℕ) : keep n ⊆ graphNodes n := by
  intro x hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  exact col_mem (mem_range.mp hj) _

theorem correspondence (n : ℕ) (H : ℕ → ℕ → Bool) (i : ℕ) (c : V → Bool) :
    linearAnswer (keep n) (path n H i).toFinset c =
    linearAnswer (range n) (block n H i) (fun j => c (col j true)) := by
  have inj : Function.Injective (fun j => col j true) := by
    intro x y eq
    simpa [col] using eq
  rw [linearAnswer,linearAnswer,keep,sum_image inj.injOn]
  apply sum_congr rfl
  intro j hj
  simp only [incidence,on_column H i j (mem_range.mp hj),block,mem_filter,hj,true_and]

theorem graph_mass (h : Normal n H) (c : V → Bool) :
    n*(n-1) ≤ 4 * RMS.squares (range n) (fun i => (path n H i).toFinset) (keep n) c := by
  unfold RMS.squares
  simp_rw [correspondence]
  exact h.mass (fun j => c (col j true))

theorem symmetric_power (r : ℕ) :
    ∃ H, Normal (2^r) H ∧ ∀ i j, H i j = H j i := by
  induction r with
  | zero =>
    refine ⟨fun _ _ => true,⟨by decide,fun _ _ => rfl,?_⟩,fun _ _ => rfl⟩
    intro j hj k hk
    have := show j = 0 by simpa using hj
    have := show k = 0 by simpa using hk
    subst j k
    simp [entry,sign]
  | succ r ih =>
    obtain ⟨H,h,sym⟩ := ih
    rw [pow_succ,mul_two]
    refine ⟨_,h.double,?_⟩
    intro i j
    unfold extend
    by_cases a : i < 2^r <;> by_cases b : j < 2^r <;> simp only [a,b,↓reduceIte] <;>
      simp [sym]

theorem distinct_paths (h : Normal n H) (sym : ∀ i j, H i j = H j i) :
    Set.InjOn (path n H) (range n) := by
  intro i hi j hj eq
  by_contra ne
  have orth := h.orth i (mem_range.mp hi) j (mem_range.mp hj)
  have same : ∀ x ∈ range n, entry H x i = entry H x j := by
    intro x hx
    have a := (on_column H i x (mem_range.mp hx) (H i x)).mpr rfl
    rw [eq] at a
    have b := (on_column H j x (mem_range.mp hx) (H i x)).mp a
    unfold entry
    rw [sym x i,sym x j,b]
  have also := h.orth i (mem_range.mp hi) i (mem_range.mp hi)
  have e : (∑ x ∈ range n, entry H x i * entry H x i) =
      ∑ x ∈ range n, entry H x i * entry H x j := sum_congr rfl
    (fun x hx => congrArg (entry H x i * ·) (same x hx))
  rw [orth,also] at e
  simp [ne] at e
  exact h.pos.ne' e

theorem example_family (r : ℕ) :
    let n := 2^r
    ∃ H, (graphNodes n).card = 2*n+2 ∧ ((range n).image (path n H)).card = n ∧
      (∀ i ∈ range n, route (step n) src (dst n) (path n H i) ∧
        (path n H i).Nodup ∧ steps (path n H i) = n+1 ∧
        ∀ q, route (step n) src (dst n) q → n+1 ≤ steps q) ∧
      keep n ⊆ graphNodes n ∧ ∀ c : V → Bool, n*(n-1) ≤
        4 * RMS.squares (range n) (fun i => (path n H i).toFinset) (keep n) c := by
  obtain ⟨H,h,sym⟩ := symmetric_power r
  exact ⟨H,graph_size _,(card_image_of_injOn (distinct_paths h sym)).trans (card_range _),
    fun i _ => equal_hops _ H i,kept _,graph_mass h⟩

end PathDiscrepancy.Hadamard
