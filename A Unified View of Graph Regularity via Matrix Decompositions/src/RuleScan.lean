import RuleCore
noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.Rule
open Algorithmic Learn Algorithmic.Quad
variable {V : Type} [Fintype V] (rule : Rule V)
open Cost (advance visit minimal)
variable (A : Mat V) (τ : ℝ) (Q : Mat V → Cut V) (κ : ℕ)
def outerScan (r : ℕ) :=
  visit (advance (reward A τ Q (certificate rule Q κ) r))
    (fun x => if passed A τ Q r (play x) then some (trial A τ Q (play x) r) else none)
    (Algorithmic.trials (Fintype.card V)) 0

theorem outerEq (r : ℕ) : (outerScan rule A τ Q κ r).1 =
    if h : (times A τ Q (certificate rule Q κ) r).Nonempty then
      some (trial A τ Q (state A τ Q (certificate rule Q κ) r
        ((times A τ Q (certificate rule Q κ) r).min' h)) r) else none := by
  let c := certificate rule Q κ
  let f := reward A τ Q c r
  let a := fun x => if passed A τ Q r (play x) then some (trial A τ Q (play x) r) else none
  let S := times A τ Q c r
  have hs (i) : i ∈ S ↔ i < Algorithmic.trials (Fintype.card V) ∧ a (run f i) ≠ none := by
    rw [show S = times A τ Q c r from rfl,Algorithmic.times,Finset.mem_filter,Finset.mem_range]; simp [a,state,f]
  have e := minimal (advance f) a _ (run_step f) _ S hs
  change (visit (advance f) a _ (run f 0)).1 = _
  rw [e]
  by_cases h : S.Nonempty
  · rw [dite_eq_left h,dite_eq_left h]
    exact ite_eq_left (mem_filter.mp (S.min'_mem h)).2
  · rw [dite_eq_right h,dite_eq_right h]

def attempt (r : ℕ) := if r = 0 then none else (outerScan rule A τ Q κ r).1
def scan (n : ℕ) := visit Nat.succ (attempt rule A τ Q κ) (n+1) 0

theorem scanEq (n : ℕ) :
    let S := (Icc 1 n).filter (fun r => (times A τ Q (certificate rule Q κ) r).Nonempty)
    (scan rule A τ Q κ n).1 = if h : S.Nonempty then
      let r := S.min' h
      have hr := (mem_filter.mp (S.min'_mem h)).2
      some (trial A τ Q (state A τ Q (certificate rule Q κ) r
        ((times A τ Q (certificate rule Q κ) r).min' hr)) r) else none := by
  intro S
  have hs (i) : i ∈ S ↔ i < n+1 ∧ attempt rule A τ Q κ i ≠ none := by
    simp only [S,mem_filter,mem_Icc,attempt,outerEq]
    split
    · subst i; simp
    · split <;> simp_all only [and_true,and_false,ne_eq,not_true_eq_false,Option.some_ne_none,
        not_false_eq_true]; omega
  have e := minimal Nat.succ (attempt rule A τ Q κ) id (fun _ => rfl) _ S hs
  unfold scan
  simp only [id] at e
  rw [e]
  split
  · rename_i h
    obtain ⟨l,t⟩ := mem_filter.mp (S.min'_mem h)
    rw [attempt,ite_eq_right (Nat.ne_of_gt (mem_Icc.mp l).1),outerEq,dite_eq_left t]
  · rfl
def innerScan (P : ℝ) (j : ℕ) :=
  visit (advance (pay rule A P j))
    (fun x => if check rule A P j (play x) = none then some (blend j (play x)) else none)
    (Quad.rounds V j) 0

theorem innerEq (P : ℝ) (j : ℕ) :
    (if P = 0 then unif V else (innerScan rule A P j).1.getD (unif V)) = choose rule A P j := by
  let f := pay rule A P j
  let a := fun x => if check rule A P j (play x) = none then some (blend j (play x)) else none
  have hs (i) : i ∈ good rule A P j ↔ i < Quad.rounds V j ∧ a (run f i) ≠ none := by
    rw [good,Finset.mem_filter,Finset.mem_range]; simp [a,history,f]
  have e := minimal (advance f) a _ (run_step f) _ _ hs
  unfold choose
  split
  · rfl
  change (visit (advance f) a _ (run f 0)).1.getD _ = _
  rw [e]
  split
  · rename_i h
    unfold a
    have g := (mem_filter.mp (Finset.min'_mem _ h)).2
    unfold history at g
    unfold f
    rw [ite_eq_left g]
    rfl
  · rfl
def shortLengths := (Icc 1 (Fintype.card V)).filter (fun r => (times A τ Q (certificate rule Q κ) r).Nonempty)
def initial : Option (Output V) :=
  let S := shortLengths rule A τ Q κ
  if hs : S.Nonempty then
    let r := S.min' hs
    have hr : (times A τ Q (certificate rule Q κ) r).Nonempty := (mem_filter.mp (S.min'_mem hs)).2
    let t := (times A τ Q (certificate rule Q κ) r).min' hr
    some (trial A τ Q (state A τ Q (certificate rule Q κ) r t) r)
  else none

theorem fastEq : (scan rule A τ Q κ (Fintype.card V)).1 = initial rule A τ Q κ :=
  scanEq rule A τ Q κ _
theorem fullEq : (scan rule A τ Q κ (Fintype.card V ^ 2)).1.getD (exactList A) =
    decompose rule Q κ A τ := by
  rw [scanEq]
  unfold decompose Algorithmic.search Algorithmic.lengths
  dsimp only
  split <;> rfl

end GraphRegularity.Rule
