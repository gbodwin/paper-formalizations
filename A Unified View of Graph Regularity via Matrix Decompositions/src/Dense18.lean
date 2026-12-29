import Pad18
noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.Pad
variable {V : Type} [Fintype V]

def complG (A : Mat V) : Mat V := fun p => (if p.1 = p.2 then 0 else 1) - A p

omit [Fintype V] in
theorem simple_compl {A : Mat V} (h : Simple A) : Simple (complG A) := by
  refine ⟨fun i => by simp [complG,h.1],?_,?_⟩
  · rintro ⟨i,j⟩
    have e : A (j,i) = A (i,j) := h.2.1 (i,j)
    simp [complG,eq_comm,e]
  · rintro ⟨i,j⟩
    by_cases hij : i = j
    · subst j
      simp [complG,h.1]
    rcases h.2.2 (i,j) with e|e <;> simp [complG,hij,e]

theorem total_compl (A : Mat V) :
    total (complG A) = Fintype.card V * (Fintype.card V : ℝ) - Fintype.card V - total A := by
  have e (i j : V) : (if i = j then 0 else 1 : ℝ) = 1 - (if i = j then 1 else 0) := by
    split <;> simp
  simp only [total,Fintype.sum_prod_type,complG,e,sum_sub_distrib]
  simp

theorem compl_score (A : Mat V) (S : V → Bool) (h : bal S) :
    field (complG A) S = (Fintype.card V / 2 : ℝ)^2 - field A S := by
  have e (p : V × V) :
      (if inside (S,fun x => !S x) p then complG A p else 0) =
      (if S p.1 then 1 else 0 : ℝ) * (if S p.2 then 0 else 1) -
      (if inside (S,fun x => !S x) p then A p else 0) := by
    rcases p with ⟨i,j⟩
    by_cases hij : i = j
    · subst j
      cases hi : S i <;> simp [inside,hi]
    cases hi : S i <;> cases hj : S j <;> simp [inside,complG,hij,hi,hj]
  unfold field rect
  simp_rw [e,sum_sub_distrib]
  apply congrArg (· - _)
  rw [Fintype.sum_prod_type]
  have t : (∑ i, if S i then (1:ℝ) else 0) = Fintype.card V / 2 := by
    rw [sum_boole]
    unfold bal at h
    rw [← h]
    push_cast
    ring
  have u : (∑ i, if S i then (0:ℝ) else 1) = Fintype.card V / 2 := by
    have k : (∑ i, if S i then (0:ℝ) else 1) + (∑ i, if S i then (1:ℝ) else 0) =
        Fintype.card V := by
      rw [← sum_add_distrib]
      have eq (i : V) : (if S i then (0:ℝ) else 1) + (if S i then (1:ℝ) else 0) = 1 := by
        split <;> simp
      simp_rw [eq]
      simp
    linarith only [k,t]
  dsimp only
  calc
    _ = (∑ i, if S i then (1:ℝ) else 0) * (∑ i, if S i then (0:ℝ) else 1) :=
      (sum_mul_sum univ univ (fun i => if S i then (1:ℝ) else 0)
        (fun j => if S j then (0:ℝ) else 1)).symm
    _ = _ := by rw [t,u,sq]

abbrev N (V : Type) [Fintype V] := Fintype.card V
abbrev Big (V : Type) [Fintype V] := X V (N V) (N V)
def large (A : Mat V) := pad A (N V) (N V)
def tol (V : Type) [Fintype V] : ℝ := 1 / (2 * (N V : ℝ)^2)

theorem size : N (Big V) = 6 * N V := by
  simp [N,Big,X,Z,Fintype.card_prod,Fintype.card_sum]
  omega

theorem crude {A : Mat V} (h : Simple A) :
    0 ≤ total A ∧ total A ≤ (N V : ℝ)^2 := by
  constructor
  · apply sum_nonneg
    intro p _
    rcases h.2.2 p with e|e <;> simp [e]
  · apply le_trans (b := ∑ _ : V × V, (1:ℝ))
    · apply sum_le_sum
      intro p _
      rcases h.2.2 p with e|e <;> simp [e]
    · simp [N,Fintype.card_prod,sq]

def Promise (A : Mat V) := Simple A ∧ (N V : ℝ)^2 ≤ 18 * total A ∧
  ∀ r, Pseudo A (fun _ => 1) r (18 * total A)

theorem promise_of {A : Mat V} (h : Simple A) (e : (N V : ℝ)^2 ≤ 18 * total A) :
    Promise A := by
  have ha (p) : |A p| ≤ 1 := by rcases h.2.2 p with t|t <;> simp [t]
  exact ⟨h,e,fun r => ⟨(dense A ha r).1,(dense A ha r).2.trans e⟩⟩

theorem both {A : Mat V} (h : Simple A) : Promise (large A) ∧ Promise (complG (large A)) := by
  have hl : Simple (large A) := simple h _ _
  have t : total (large A) = total A + 2 * (N V:ℝ) * N V := total_all A _ _
  have s : (N (Big V):ℝ) = 6 * (N V:ℝ) := by exact_mod_cast (size (V := V))
  have u : (N V:ℝ) ≤ (N V:ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) (N V)
  refine ⟨promise_of hl ?_,promise_of (simple_compl hl) ?_⟩
  · rw [t]
    change (N (Big V) : ℝ)^2 ≤ _
    rw [s]
    linarith only [(crude h).1]
  · rw [total_compl,t]
    change (N (Big V) : ℝ)^2 ≤ 18 * ((N (Big V) : ℝ) * N (Big V) - N (Big V) - _)
    rw [s]
    linarith only [(crude h).2,u,sq_nonneg (N V:ℝ)]

def relative (A : Mat V) (bisect : Bool) (ε : ℝ) (S : V → Bool) :=
  (bisect = true → bal S) ∧
  ∀ T, (bisect = true → bal T) → (1 - ε) * field A T ≤ field A S

def relativeMin (A : Mat V) (ε : ℝ) (S : V → Bool) :=
  bal S ∧ ∀ T, bal T → field A S ≤ (1 + ε) * field A T

theorem scale [Nonempty V] {A : Mat V} (h : Simple A) (S : V → Bool) :
    tol V > 0 ∧ tol V ≤ 1/2 ∧ tol V * field A S ≤ 1/2 ∧ tol V * total A ≤ 1/2 := by
  have hp : 1 ≤ (N V:ℝ)^2 := one_le_pow₀ (by exact_mod_cast Fintype.card_pos (α := V))
  have hp' : 0 < (N V:ℝ)^2 := by linarith
  have ht : tol V > 0 := by unfold tol; positivity
  have t : tol V * (N V:ℝ)^2 = 1/2 := by
    unfold tol
    field_simp
  have le := (mul_le_mul_of_nonneg_left (crude h).2 ht.le).trans t.le
  have hs : field A S ≤ total A := (bounds h _).2
  exact ⟨ht,by nlinarith only [t,mul_le_mul_of_nonneg_left hp ht.le],
    (mul_le_mul_of_nonneg_left hs ht.le).trans le,le⟩

theorem exact_of_half {A : Mat V} (h : Simple A) {S : V → Bool}
    (ha : near A false (1/2) S) : near A false 0 S := by
  refine ⟨ha.1,fun T ht => ?_⟩
  have e := ha.2 T ht
  obtain ⟨i,hi⟩ := integral h S
  obtain ⟨j,hj⟩ := integral h T
  rw [add_zero,hi,hj]
  have k : (j:ℝ) < i + 1 := by linarith
  have k' : j < i+1 := by exact_mod_cast k
  exact_mod_cast Nat.le_of_lt_succ k'

theorem max_exact [Nonempty V] {A : Mat V} (h : Simple A) {bisect : Bool}
    {S : Big V → Bool} (ha : relative (large A) bisect (tol (Big V)) S) :
    near A false 0 (S ∘ inj (N V) (N V)) := by
  apply exact_of_half h
  apply restrict (bisect := bisect)
  refine ⟨ha.1,fun T ht => ?_⟩
  change field (large A) T ≤ field (large A) S + 1/2
  linarith only [ha.2 T ht,(scale (both h).1.1 T).2.2.1]

theorem min_exact [Nonempty V] {A : Mat V} (h : Simple A)
    {S : Big V → Bool} (ha : relativeMin (complG (large A)) (tol (Big V)) S) :
    near A false 0 (S ∘ inj (N V) (N V)) := by
  apply exact_of_half h
  apply restrict (bisect := true)
  refine ⟨fun _ => ha.1,fun T ht => ?_⟩
  change field (large A) T ≤ field (large A) S + 1/2
  have e : field (complG (large A)) S ≤ field (complG (large A)) T + 1/2 := by
    linarith only [ha.2 T (ht rfl),(scale (both h).2.1 T).2.2.1]
  rw [compl_score _ _ ha.1,compl_score _ _ (ht rfl)] at e
  linarith only [e]
end GraphRegularity.Pad
