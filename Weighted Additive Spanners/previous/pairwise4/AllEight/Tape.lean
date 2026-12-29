import AllEight.Mean
open Finset
namespace WA.Exec.Eight
variable {V : Type} [LinearOrder V] [Fintype V]
local notation "n" => Fintype.card V

structure Result (V : Type) where
  centers : Finset V
  graph : Ed V
  core : Exec.Output V

def propose (N : Network V) (R : Finset V) : Result V :=
  let a := Exec.solve N R
  ⟨R,Two.stars N R ∪ links N R ∪ a.graph,a⟩

variable {p : Policy}

/-- Stop at the first graph within the selected size cap. -/
def attempt (p : Policy) (N : Network V) : List (Finset V) → Option (Result V)
  | [] => none
  | R::rs =>
    let H := propose N R
    if #H.graph ≤ limit p V then some H else attempt p N rs

theorem exhausted (p : Policy) (N : Network V) (rs : List (Finset V)) :
    attempt p N rs = none ↔ ∀ R ∈ rs, limit p V < #(trial N R) := by
  induction rs with
  | nil => simp [attempt]
  | cons R rs ih =>
    by_cases h : #(propose N R).graph ≤ limit p V
    · simp [attempt,propose,trial] at h ⊢; simp [h]
    simp only [attempt,h,↓reduceIte,ih,List.forall_mem_cons]; exact (and_iff_right (Nat.lt_of_not_ge h)).symm

theorem attempt_spec {N : Network V} {rs : List (Finset V)} {o : Result V}
    (e : attempt p N rs = some o) :
    ∃ before after, rs = before ++ o.centers :: after ∧ attempt p N before = none ∧
      o = propose N o.centers ∧ #o.graph ≤ limit p V := by
  induction rs with
  | nil => simp [attempt] at e
  | cons R rs ih =>
    rw [attempt] at e
    by_cases h : #(propose N R).graph ≤ limit p V
    · simp only [h,↓reduceIte,Option.some.injEq] at e
      subst o
      exact ⟨[],rs,rfl,rfl,rfl,h⟩
    simp only [h,↓reduceIte] at e
    obtain ⟨b,a,rfl,hb,eq,le⟩ := ih e
    exact ⟨R::b,a,rfl,by simp [attempt,h,hb],eq,le⟩

/-- No entropy is needed for totality. An empty tape runs just the greedy solver. -/
def solve (p : Policy) (N : Network V) (rs : List (Finset V)) : Result V :=
  match attempt p N rs with
  | some o => o
  | none => propose N (roots N)

theorem solve_spec (p : Policy) (N : Network V) (rs : List (Finset V)) :
    let o := solve p N rs
    o.graph = trial N o.centers ∧ o.core = Exec.solve N o.centers ∧
    #o.graph ≤ limit p V ∧ Spans N.real o.graph univ (8*N.real.W) ∧
    Independent.Preserves N.real o.graph univ (8*N.real.W) ∧
    #o.graph^3 ≤ (2*coeff p*n)^3*n := by
  have ok : solve p N rs = propose N (solve p N rs).centers ∧
      #(solve p N rs).graph ≤ limit p V := by
    unfold solve
    cases h : attempt p N rs with
    | none =>
      refine ⟨rfl,(greedy_size N).trans ?_⟩
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (show 9 ≤ coeff p by cases p <;> decide))
    | some o =>
      obtain ⟨_,_,_,_,eq,sz⟩ := attempt_spec h
      exact ⟨eq,sz⟩
  have eq : (solve p N rs).graph = trial N (solve p N rs).centers := congrArg Result.graph ok.1
  have sp := trial_spec N (solve p N rs).centers
  rw [← eq] at sp
  exact ⟨eq,congrArg Result.core ok.1,ok.2,sp,Independent.equivalent.mp sp,power_bound p _ ok.2⟩

theorem failure (p : Policy) (N : Network V) (k : ℕ) :
    (draws (law V) k).prob (fun z => attempt p N (Two.tape _ k z) = none) ≤ rate p^k := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact ((draws (law V) 0).mono (fun _ => ind_le _)).trans ((Law.const ..).le)
  | succ k ih =>
    let f := fun R => limit p V < #(trial N R)
    let g := fun s => attempt p N (Two.tape _ k s) = none
    rw [draws,pow_succ']
    apply le_trans _ (((law V).joint (draws (law V) k) f g).le.trans
      (mul_le_mul (rejection p N) ih ((draws (law V) k).nnProb g) (by cases p <;> norm_num [rate])))
    apply Law.prob_mono
    rintro ⟨x,xs⟩ hx
    rw [Two.tape,exhausted] at hx
    exact ⟨hx x (List.mem_cons_self ..),(exhausted ..).mpr
      (fun R h => hx R (List.mem_cons_of_mem _ h))⟩

end WA.Exec.Eight
