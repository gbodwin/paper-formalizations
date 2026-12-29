import Disconnected
namespace MLWAS.Correction
open Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {G : Graph V} {T : ℕ → Finset V}
  {L C : ℕ} {f : ℕ → Edges V}

def logPrice (V : Type) [Fintype V] (C : ℕ) : ℝ :=
  7920 * Fintype.card V * ((C:ℝ)+1)^3 * (Repair.bits (Fintype.card V):ℝ)^3

theorem logarithmic (w : G.W ≤ C * Repair.bits (Fintype.card V)) :
    charge G ≤ logPrice V C := by
  let n := Fintype.card V
  let b := Repair.bits n
  have ub : budget G ≤ (C+1)*b := by
    unfold budget
    rw [add_mul,one_mul,add_comm (C*b)]
    exact Nat.add_le_add_left w _
  have t : G.W ≤ (C+1)*b := (Nat.le_add_left G.W b).trans ub
  unfold charge logPrice
  exact_mod_cast (show 7920*n*G.W*(budget G)^2 ≤ 7920*n*(C+1)^3*b^3 from
    (Nat.mul_le_mul (Nat.mul_le_mul_left (7920*n) t)
      (Nat.pow_le_pow_left ub 2)).trans_eq (by ring))

theorem every_run (h : Antitone T) (hw : 1 ≤ G.W)
    (w : G.W ≤ C * Repair.bits (Fintype.card V)) (r : Run G T L f) :
    Correct G h L f (logPrice V C) :=
  round_five h (by unfold logPrice; positivity) fun i hi =>
    raise (job_spec hw ((kept h).mp hi).2 (r i hi)) (logarithmic w)

/-- The corrected Theorem 5, comparing to every feasible family, including
    arbitrary disconnected inputs. The logarithmic weight hypothesis is finite.
    The level minimum is zero by convention when no set has two members. -/
theorem theorem_five (G : Graph V) (h : Antitone T) (L : ℕ) (hw : 1 ≤ G.W)
    (w : G.W ≤ C * Repair.bits (Fintype.card V)) :
    ∃ f, Run G T L f ∧
      Feasible (network G (2*G.W) T h) L (install T L f) ∧
      (∀ i < L, (T i).card ≤ 1 → install T L f i = ∅) ∧
      ((∀ i < L, (T i).card ≤ 1) → cost L (install T L f) = 0) ∧
      ∀ R, Feasible (network G (2*G.W) T h) L R →
        (cost L (install T L f):ℝ) ≤
          31680 * Fintype.card V * ((C:ℝ)+1)^3 * (Repair.bits (Fintype.card V):ℝ)^3 /
            Real.sqrt (minimum T L) * cost L R := by
  obtain ⟨f,r⟩ := run_exists G T L
  obtain ⟨a,b,c,d⟩ := every_run h hw w r
  refine ⟨f,r,a,b,c,fun R ok => (d R ok).trans_eq ?_⟩
  unfold logPrice
  ring

theorem nontrivial_top (G : Graph V) (h : Antitone T) (p : 0 < L)
    (s : 1 < (T (L-1)).card) (hw : 1 ≤ G.W)
    (w : G.W ≤ C * Repair.bits (Fintype.card V)) :
    ∃ f, Run G T L f ∧ Feasible (network G (2*G.W) T h) L (install T L f) ∧
      ∀ R, Feasible (network G (2*G.W) T h) L R →
        (cost L (install T L f):ℝ) ≤
          31680 * Fintype.card V * ((C:ℝ)+1)^3 * (Repair.bits (Fintype.card V):ℝ)^3 /
            Real.sqrt (T (L-1)).card * cost L R := by
  obtain ⟨f,r,a,_,_,b⟩ := theorem_five G h L hw w
  rw [(final_set h p s).2] at b
  exact ⟨f,r,a,b⟩

theorem source_five (G : Graph V) (h : Antitone T) (L : ℕ)
    (c : ConnectedOn G (T 0)) (hw : 1 ≤ G.W)
    (w : G.W ≤ C * Repair.bits (Fintype.card V)) :
    Correct G h L (literal G ∘ T) (logPrice V C) ∧
    Correct G h L (solve G ∘ T) (2*base G) := by
  refine ⟨every_run h hw w ?_,(connected_five h c hw L).2⟩
  intro i hi
  rw [Job,ite_eq_left (live_connected h c i hi)]
  rfl

omit [Fintype V] in
theorem no_demands (G : Graph V) (h : Antitone T) (e : ∀ i < L, (T i).card ≤ 1) :
    Feasible (network G (2*G.W) T h) L (fun _ => ∅) ∧
    cost L (fun _ => (∅ : Edges V)) = 0 :=
  ⟨⟨fun i hi => tiny (e i hi),fun _ _ _ _ => Subset.rfl⟩,by simp [cost]⟩

omit [Fintype V] in
theorem zero_weight_bound (h : Antitone T) (w : G.W = 0) (L : ℕ) :
    Feasible (network G (2*G.W) T h) L (fun _ => ∅) ∧
    cost L (fun _ => (∅ : Edges V)) = 0 := by
  have a : G.E = ∅ := eq_empty_iff_forall_notMem.mpr fun e he => by
    obtain ⟨l,u⟩ := G.bounds e he
    omega
  refine ⟨⟨fun i _ => ⟨empty_subset _,?_⟩,fun _ _ _ _ => Subset.rfl⟩,by simp [cost]⟩
  exact a ▸ (network G (2*G.W) T h).full i

end
end MLWAS.Correction
