import ReachabilityPreservers.Uniform
import ReachabilityPreservers.Counters

namespace ReachabilityPreservers.Schedule
open Finset
variable {k : ℕ}

/-- The active list at the start of tick j+1 has precisely the jobs
whose service time exceeds j. A round includes all jobs at its last tick. -/
def ticks (t : Fin k → ℕ) (D : ℕ) :=
  ∑ j ∈ range D, (univ.filter (fun i => j < t i)).card

theorem ticks_eq (t : Fin k → ℕ) (D : ℕ) :
    ticks t D = ∑ i, min (t i) D := by
  unfold ticks
  simp only [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← card_filter]
  have h : (range D).filter (fun j => j < t i) = range (min (t i) D) := by
    ext j
    simp [lt_min_iff,and_comm]
  rw [h,card_range]

/-- The set of successes visible at the end of this particular tick. -/
def ready (t : Fin k → ℕ) (ok : Fin k → Bool) (d : ℕ) :=
  univ.filter fun i => t i = d ∧ ok i = true

def sweep (t : Fin k → ℕ) (ok : Fin k → Bool) (start : ℕ) :
    ℕ → Option (Fin k)
  | 0 => none
  | fuel+1 =>
    if h : (ready t ok start).Nonempty then some ((ready t ok start).min' h)
    else sweep t ok (start+1) fuel

theorem sweep_first (t : Fin k → ℕ) (ok : Fin k → Bool) (w : Fin k)
    (yes : ok w = true)
    (best : ∀ j, ok j = true → t w ≤ t j ∧ (t w = t j → w ≤ j))
    (start fuel : ℕ) (lo : start ≤ t w) (hi : t w < start + fuel) :
    sweep t ok start fuel = some w := by
  induction fuel generalizing start with
  | zero => omega
  | succ fuel ih =>
    rw [sweep]
    split
    next h =>
      let i := (ready t ok start).min' h
      have m : i ∈ ready t ok start := min'_mem _ _
      obtain ⟨eq,y⟩ := (mem_filter.mp m).2
      have a := best i y
      have g : t w = start := by omega
      exact congrArg some (le_antisymm (min'_le _ _ (mem_filter.mpr ⟨mem_univ _,g,yes⟩))
        (a.2 (g.trans eq.symm)))
    next h =>
      have : t w ≠ start := fun e => h ⟨w,mem_filter.mpr ⟨mem_univ _,e,yes⟩⟩
      exact ih _ (by omega) (by omega)

theorem sweep_none (t : Fin k → ℕ) (ok : Fin k → Bool)
    (no : ∀ i, ok i ≠ true) (start fuel : ℕ) : sweep t ok start fuel = none := by
  induction fuel generalizing start with
  | zero => rfl
  | succ fuel ih =>
    rw [sweep]
    split
    next h =>
      obtain ⟨i,m⟩ := h
      exact (no i (mem_filter.mp m).2.2).elim
    exact ih _


open Uniform
open scoped Classical
variable {V : Type*} [DecidableEq V] {G P : Graph V} {S : Finset V} {x : Fin k → V × V}

noncomputable def legal (G P : Graph V) (x : Fin k → V × V) :=
  fun i => decide (x i ∉ blocked G P)

theorem win (hx : x ∈ samples k G) (hs : 0 < S.card) (h : ¬ failed G P x) :
    let t := fun i => scans S [] G (x i)
    let w := winner G P (scans S) x h
    let D := scans S [] G w
    (sweep t (legal G P x) 1 (energy G S)).map x = some w ∧
    k + 2*ticks t D + k*D = raceCharge G S x w := by
  let i := (winner_exists G P (scans S) x h).choose
  have u := (winner_exists G P (scans S) x h).choose_spec
  let t := fun j => scans S [] G (x j)
  have yes : legal G P x i = true := decide_eq_true u.1
  have b : t i + energy (G.erase (x i)) S = energy G S :=
    energy_step S (Fintype.mem_piFinset.mp hx i)
  have p : 1 ≤ t i := by unfold t scans; omega
  have z := sweep_first t _ i yes (fun j hj => u.2 j (of_decide_eq_true hj))
    1 (energy G S) p (by omega)
  exact ⟨congrArg (Option.map x) z,by simp only [ticks_eq,raceCharge]⟩

theorem fail (hx : x ∈ samples k G) (h : failed G P x) (S : Finset V) :
    let t := fun i => scans S [] G (x i)
    sweep t (legal G P x) 1 (energy G S) = none ∧
      k + ticks t (energy G S) = failedCharge G S x := by
  refine ⟨sweep_none _ (legal G P x) (fun i e => (show x i ∉ blocked G P from of_decide_eq_true e) (h i)) _ _,?_⟩
  rw [ticks_eq,failedCharge]
  congr 1
  apply sum_congr rfl
  intro i _
  exact min_eq_left (Nat.le.intro (energy_step S (Fintype.mem_piFinset.mp hx i)))

end ReachabilityPreservers.Schedule
