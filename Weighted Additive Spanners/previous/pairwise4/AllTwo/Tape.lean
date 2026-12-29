import AllTwo.Mean
import AllTwo.Greedy
open Finset
namespace WA.Exec.Two
variable {V : Type} [LinearOrder V] [Fintype V]
local notation "n" => Fintype.card V

structure Result (V : Type) where
  centers : Finset V
  graph : Ed V

/-- Stop at the first graph within the reference code's exact size cap. -/
def attempt (N : Network V) : List (Finset V) → Option (Result V)
  | [] => none
  | R::rs =>
    let H := trial N R
    if #H ≤ limit V then some ⟨R,H⟩ else attempt N rs

theorem exhausted (N : Network V) (rs : List (Finset V)) :
    attempt N rs = none ↔ ∀ R ∈ rs, limit V < #(trial N R) := by
  induction rs with
  | nil => simp [attempt]
  | cons R rs ih =>
    by_cases h : #(trial N R) ≤ limit V
    · simp [attempt,h,Nat.not_lt.mpr h]
    simp [attempt,h,ih,Nat.lt_of_not_ge h]

theorem attempt_spec {N : Network V} {rs : List (Finset V)} {o : Result V}
    (e : attempt N rs = some o) :
    ∃ before after, rs = before ++ o.centers :: after ∧ attempt N before = none ∧
      o.graph = trial N o.centers ∧ #o.graph ≤ limit V := by
  induction rs with
  | nil => simp [attempt] at e
  | cons R rs ih =>
    rw [attempt] at e
    by_cases h : #(trial N R) ≤ limit V
    · simp only [h,↓reduceIte,Option.some.injEq] at e
      subst o
      exact ⟨[],rs,rfl,rfl,rfl,h⟩
    simp only [h,↓reduceIte] at e
    obtain ⟨b,a,rfl,hb,eq,le⟩ := ih e
    exact ⟨R::b,a,rfl,by simp [attempt,h,hb],eq,le⟩

/-- No entropy is needed for totality. An empty tape runs just the greedy solver. -/
def solve (N : Network V) (rs : List (Finset V)) : Result V :=
  match attempt N rs with
  | some o => o
  | none => let R := roots N; ⟨R,trial N R⟩

theorem solve_spec (N : Network V) (rs : List (Finset V)) :
    let o := solve N rs
    o.graph = trial N o.centers ∧ #o.graph ≤ limit V ∧
    Spans N.real o.graph univ (2*N.real.W) ∧
    Independent.Preserves N.real o.graph univ (2*N.real.W) ∧
    #o.graph^2 ≤ (4*n)^2*n := by
  have ok : (solve N rs).graph = trial N (solve N rs).centers ∧ #(solve N rs).graph ≤ limit V := by
    unfold solve
    cases h : attempt N rs with
    | none => exact ⟨rfl,greedy_size N⟩
    | some o =>
      obtain ⟨_,_,_,_,eq,sz⟩ := attempt_spec h
      exact ⟨eq,sz⟩
  have sp := trial_spec N (solve N rs).centers
  rw [← ok.1] at sp
  exact ⟨ok.1,ok.2,sp,Independent.equivalent.mp sp,power_bound _ ok.2⟩

noncomputable section
/-- Flatten the earlier product law's nested tuples into actual input lists. -/
def tape (α : Type) : (k : ℕ) → Draw α k → List α
  | 0, _ => []
  | k+1, (x,xs) => x :: tape α k xs

theorem tape_length (α : Type) (k : ℕ) (s : Draw α k) : (tape α k s).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => obtain ⟨x,xs⟩ := s; simp [tape,ih]

/-- Include each vertex independently with probability 1/d, d = ceiling sqrt n.
On an empty graph the unique possible root set is empty. -/
def law (V : Type) [Fintype V] : Law (Finset V) :=
  bern V (reciprocal (max 1 (degree (Fintype.card V))) (by omega))

theorem rejection (N : Network V) :
    (law V).prob (fun R => limit V < #(trial N R)) ≤ 3/4 := by
  by_cases hn : 0 < n
  · have hd : 0 < degree n := by simp [degree,Nat.ne_of_gt hn]
    have mean : (law V).avg (fun R => (#(trial N R):ℝ)) ≤ 3/4 * (limit V:ℝ) := by
      unfold law
      simp only [max_eq_right (show 1 ≤ degree n from hd)]
      simpa [limit] using trial_mean N hd (degree_bounds n).1
    have hpos : 0 < (limit V:ℝ) := by unfold limit; positivity
    apply le_of_mul_le_mul_right _ hpos
    unfold Law.prob
    rw [← Law.scale]
    apply le_trans _ mean
    apply Law.mono
    intro R
    by_cases h : limit V < #(trial N R)
    · rw [ind_yes h,one_mul]
      exact_mod_cast h.le
    rw [ind_no h,zero_mul]
    positivity
  have hz : n = 0 := by omega
  apply le_trans _ (show (0:ℝ) ≤ 3/4 by norm_num)
  rw [← (law V).const 0]
  apply Law.mono
  intro R
  have h : ¬ limit V < #(trial N R) := by
    have m : R = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero ((card_le_univ R).trans hz.le))
    have u : (univ : Finset V) = ∅ := card_eq_zero.mp (by simp [hz])
    simp [trial,stars,uncovered,forest,u,m]
  exact (ind_no h).le

theorem failure (N : Network V) (k : ℕ) :
    (draws (law V) k).prob (fun z => attempt N (tape _ k z) = none) ≤ (3/4:ℝ)^k := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact ((draws (law V) 0).mono (fun _ => ind_le _)).trans ((Law.const ..).le)
  | succ k ih =>
    let f := fun R => limit V < #(trial N R)
    let g := fun s => attempt N (tape _ k s) = none
    rw [draws,pow_succ']
    apply le_trans _ (((law V).joint (draws (law V) k) f g).le.trans
      (mul_le_mul (rejection N) ih ((draws (law V) k).nnProb g) (by positivity)))
    apply Law.prob_mono
    rintro ⟨x,xs⟩ hx
    rw [tape,exhausted] at hx
    exact ⟨hx x (List.mem_cons_self ..),(exhausted ..).mpr
      (fun R h => hx R (List.mem_cons_of_mem _ h))⟩

end
end WA.Exec.Two
