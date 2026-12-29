import MLWAS.Search
namespace MLWAS.Repair
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {G : Graph V} {H F K : Edges V} {x y z : V}
  {S : Finset V} {d t i j a b k c N : ℕ} {D : Trip G}

variable [Fintype V] {T : ℕ → Finset V} {L : ℕ} {R f : ℕ → Edges V}

theorem search_bound (nested : Antitone T)
    (out : ∀ i < L, Result G (root V) (T i) (f i))
    (ok : Feasible (network G (2*G.W) T nested) L R) :
    Feasible (network G (2*G.W) T nested) L (rounding L f) ∧
    cost L (rounding L f) ≤ 16 * overhead G * (root V).B * cost L R ∧
    (cost L (rounding L f):ℝ)*Real.sqrt (T 0).card ≤
      32 * overhead G * Fintype.card V * cost L R := by
  obtain ⟨good,bound⟩ := approx_round
    (P := network G (2*G.W) T nested) (L := L) (q := 4*(overhead G:ℝ)*(root V).B) (by positivity)
    (f := f) (fun i hi => (result_spec (out i hi)).1)
    (fun i hi H h => by exact_mod_cast (result_spec (out i hi)).2 H h) ok
  refine ⟨good,?_,(mul_le_mul_of_nonneg_right bound (Real.sqrt_nonneg _)).trans ?_⟩
  · have aux : (cost L (rounding L f):ℝ) ≤ 16*overhead G*(root V).B*cost L R := by
      convert bound using 1
      ring
    exact_mod_cast aux
  · convert mul_le_mul_of_nonneg_left (root_bound (T 0))
      (show 0 ≤ 16 * (overhead G:ℝ) * cost L R by positivity) using 1 <;> ring

/-- Constructive trial traces and no fractional solver. Feasibility, the
    stronger uniform bound and the advertised dependence on the first level. -/
theorem search_five (G : Graph V) (nested : Antitone T) (L : ℕ) :
    ∃ f, (∀ i < L, Result G (root V) (T i) (f i)) ∧
      Feasible (network G (2*G.W) T nested) L (rounding L f) ∧
      ∀ R, Feasible (network G (2*G.W) T nested) L R →
        cost L (rounding L f) ≤ 16*overhead G*(root V).B*cost L R ∧
        (cost L (rounding L f):ℝ)*Real.sqrt (T 0).card ≤
          32*overhead G*Fintype.card V*cost L R := by
  let f := fun i => (result_exists G (root V) (T i)).choose
  have out : ∀ i < L, Result G (root V) (T i) (f i) :=
    fun i _ => (result_exists G (root V) (T i)).choose_spec
  exact ⟨f,out,round_valid (fun i hi => (result_spec (out i hi)).1),
    fun _ ok => (search_bound nested out ok).2⟩

end
end MLWAS.Repair
