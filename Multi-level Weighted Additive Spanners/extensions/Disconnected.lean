import IntegerLogs
namespace MLWAS.Correction
open Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {G : Graph V} {S : Finset V} {H : Edges V}
  {T : ℕ → Finset V} {L : ℕ} {f : ℕ → Edges V}

/-- The only change on inputs with terminals isolated from other terminals
    is to use the earlier integral trace solver for that job. -/
def Job (G : Graph V) (S : Finset V) (H : Edges V) :=
  if Live G S then H = literal G S else Repair.Result G (Repair.root V) S H

def Run (G : Graph V) (T : ℕ → Finset V) (L : ℕ) (f : ℕ → Edges V) :=
  ∀ i < height T L, Job G (T i) (f i)

theorem run_exists (G : Graph V) (T : ℕ → Finset V) (L : ℕ) :
    ∃ f, Run G T L f := by
  have e : ∀ S, ∃ H, Job G S H := by
    intro S
    by_cases l : Live G S
    · exact ⟨_,by rw [Job,ite_eq_left l]⟩
    simpa only [Job,ite_eq_right l] using Repair.result_exists G (Repair.root V) S
  exact ⟨fun i => (e (T i)).choose,fun i _ => (e (T i)).choose_spec⟩

def charge (G : Graph V) : ℝ := 7920*Fintype.card V*G.W*(budget G:ℝ)^2

theorem printed_le (G : Graph V) (hw : 1 ≤ G.W) : 2*paper G ≤ charge G := by
  have w : (1:ℝ) ≤ G.W := by exact_mod_cast hw
  have b : (G.W:ℝ) ≤ budget G := by exact_mod_cast (show G.W ≤ budget G from Nat.le_add_left ..)
  have sq : Real.sqrt G.W ≤ (budget G:ℝ)^2 := by
    have e := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) G.W)
    have a := Real.one_le_sqrt.mpr w
    nlinarith
  unfold paper base charge
  rw [← mul_assoc]
  apply mul_le_mul _ sq (Real.sqrt_nonneg _) (by positivity)
  nlinarith [show (0:ℝ) ≤ Fintype.card V * (G.W:ℝ) by positivity]

theorem backup (hw : 1 ≤ G.W) (r : Repair.Result G (Repair.root V) S H) :
    AtLevel G S H (charge G) := by
  obtain ⟨a,b⟩ := Repair.result_spec r
  refine ⟨a,fun K ok => ?_⟩
  have c : (H.card:ℝ) ≤ 4*Repair.overhead G*(Repair.root V).B*K.card := by
    exact_mod_cast b K ok
  have l : (Repair.overhead G:ℝ) ≤ 990*G.W*(budget G:ℝ)^2 := by
    exact_mod_cast overhead_bound G hw
  calc
    _ ≤ 4*Repair.overhead G*(Repair.root V).B*K.card*Real.sqrt S.card :=
      mul_le_mul_of_nonneg_right c (by positivity)
    _ = 4*(Repair.overhead G:ℝ)*K.card*((Repair.root V).B*Real.sqrt S.card) := by ring
    _ ≤ 4*(990*(G.W:ℝ)*(budget G:ℝ)^2)*K.card*(2*Fintype.card V) := by
      have z := Repair.root_bound S
      gcongr
    _ = _ := by unfold charge; ring

theorem job_spec (hw : 1 ≤ G.W) (s : 1 < S.card) (r : Job G S H) :
    AtLevel G S H (charge G) := by
  unfold Job at r
  split at r
  next l =>
    subst H
    exact raise (price (by unfold paper base; positivity) l (literal_size G S hw s)) (printed_le G hw)
  exact backup hw r

theorem disconnected_five (h : Antitone T) (hw : 1 ≤ G.W) (r : Run G T L f) :
    Correct G h L f (charge G) :=
  round_five h (by unfold charge; positivity) fun i hi =>
    job_spec hw ((kept h).mp hi).2 (r i hi)

end
end MLWAS.Correction
