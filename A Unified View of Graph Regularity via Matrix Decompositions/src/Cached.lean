import CheckSize
import FastRecord
noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.Cost
open Learn Algorithmic Algorithmic.Quad
variable {V : Type} [Fintype V]

/-- Short-circuit scan. Update only on failure. -/
def visit {X Y : Type} (step : X → X) (accept : X → Option Y) :
    ℕ → X → Option Y × ℕ
  | 0,_ => (none,0)
  | t+1,x =>
      match accept x with
      | some u => (some u,1)
      | none =>
        let rest := visit step accept t (step x)
        (rest.1,rest.2+1)

variable {X Y : Type} (step : X → X) (accept : X → Option Y)
theorem visits (t : ℕ) (x : X) : (visit step accept t x).2 ≤ t := by
  induction t generalizing x with
  | zero => exact le_rfl
  | succ t ih =>
    rw [visit]; cases accept x
    · exact Nat.succ_le_succ (ih _)
    · exact Nat.succ_pos _

theorem locate (x : ℕ → X) (hx : ∀ i, x (i+1) = step (x i))
    (t k : ℕ) (h : ∀ j < t, accept (x (k+j)) = none) :
    (visit step accept t (x k)).1 = none := by
  induction t generalizing k with
  | zero => rfl
  | succ t ih =>
    rw [visit,show accept (x k) = none by simpa using h 0 (by omega),← hx]
    exact ih _ fun j hj => by rw [show k+1+j = k+(j+1) by omega]; exact h _ (by omega)

theorem hit (x : ℕ → X) (hx : ∀ i, x (i+1) = step (x i))
    (t k i : ℕ) (hi : i < t) (h : ∀ j < i, accept (x (k+j)) = none)
    (hu : accept (x (k+i)) ≠ none) :
    (visit step accept t (x k)).1 = accept (x (k+i)) := by
  induction t generalizing k i with
  | zero => omega
  | succ t ih =>
    cases i with
    | zero =>
      simp only [Nat.add_zero] at hu ⊢
      rw [visit]; cases e : accept (x k)
      · contradiction
      · rfl
    | succ i =>
      rw [visit,show accept (x k) = none by simpa using h 0 (by omega),← hx]
      rw [show k+i.succ = k+1+i by omega] at hu ⊢
      exact ih _ _ (by omega) (fun j hj => by
        rw [show k+1+j = k+(j+1) by omega]; exact h _ (by omega)) hu

theorem minimal (x : ℕ → X) (hx : ∀ i, x (i+1) = step (x i)) (t : ℕ)
    (s : Finset ℕ) (hs : ∀ i, i ∈ s ↔ i < t ∧ accept (x i) ≠ none) :
    (visit step accept t (x 0)).1 =
      if h : s.Nonempty then accept (x (s.min' h)) else none := by
  split
  · rename_i h
    obtain ⟨ht,hu⟩ := (hs _).mp (s.min'_mem h)
    have pre : ∀ j < s.min' h, accept (x (0+j)) = none := by
      intro j hj
      rw [zero_add]
      by_contra he
      exact (not_le.mpr hj) (s.min'_le j ((hs _).mpr ⟨hj.trans ht,he⟩))
    simpa using hit step accept x hx t 0 _ ht pre (by simpa using hu)
  · rename_i h
    exact locate step accept x hx t 0 fun j hj => by
      rw [zero_add]; by_contra he; exact h ⟨j,(hs _).mpr ⟨hj,he⟩⟩

def advance (f : (V → ℝ) → V → ℝ) (x : V → ℝ) := update x (f (play x))
variable (A : Mat V) (τ : ℝ) (Q : Mat V → Cut V) (κ : ℕ)

def outerScan (r : ℕ) :=
  visit (advance (reward A τ Q (certificate Q κ) r))
    (fun x => if passed A τ Q r (play x) then some (trial A τ Q (play x) r) else none)
    (Algorithmic.trials (Fintype.card V)) 0

theorem outerEq (r : ℕ) : (outerScan A τ Q κ r).1 =
    if h : (times A τ Q (certificate Q κ) r).Nonempty then
      some (trial A τ Q (state A τ Q (certificate Q κ) r
        ((times A τ Q (certificate Q κ) r).min' h)) r) else none := by
  let c := certificate Q κ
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

def attempt (r : ℕ) := if r = 0 then none else (outerScan A τ Q κ r).1
def scan (n : ℕ) := visit Nat.succ (attempt A τ Q κ) (n+1) 0

theorem scanEq (n : ℕ) :
    let S := (Icc 1 n).filter (fun r => (times A τ Q (certificate Q κ) r).Nonempty)
    (scan A τ Q κ n).1 = if h : S.Nonempty then
      let r := S.min' h
      have hr := (mem_filter.mp (S.min'_mem h)).2
      some (trial A τ Q (state A τ Q (certificate Q κ) r
        ((times A τ Q (certificate Q κ) r).min' hr)) r) else none := by
  intro S
  have hs (i) : i ∈ S ↔ i < n+1 ∧ attempt A τ Q κ i ≠ none := by
    simp only [S,mem_filter,mem_Icc,attempt,outerEq]
    split
    · subst i; simp
    · split <;> simp_all only [and_true,and_false,ne_eq,not_true_eq_false,Option.some_ne_none,
        not_false_eq_true]; omega
  have e := minimal Nat.succ (attempt A τ Q κ) id (fun _ => rfl) _ S hs
  unfold scan
  simp only [id] at e
  rw [e]
  split
  · rename_i h
    obtain ⟨l,t⟩ := mem_filter.mp (S.min'_mem h)
    rw [attempt,ite_eq_right (Nat.ne_of_gt (mem_Icc.mp l).1),outerEq,dite_eq_left t]
  · rfl

theorem fastEq : (scan A τ Q κ (Fintype.card V)).1 = Fast.initial A τ Q κ :=
  scanEq A τ Q κ _
theorem fullEq : (scan A τ Q κ (Fintype.card V ^ 2)).1.getD (exactList A) =
    decompose Q κ A τ := by
  rw [scanEq]
  unfold decompose Algorithmic.search Algorithmic.lengths
  dsimp only
  split <;> rfl

def innerScan (P : ℝ) (j : ℕ) :=
  visit (advance (pay A P j))
    (fun x => if check A P j (play x) = none then some (blend j (play x)) else none)
    (Quad.rounds V j) 0

theorem innerEq (P : ℝ) (j : ℕ) :
    (if P = 0 then unif V else (innerScan A P j).1.getD (unif V)) = choose A P j := by
  let f := pay A P j
  let a := fun x => if check A P j (play x) = none then some (blend j (play x)) else none
  have hs (i) : i ∈ Quad.good A P j ↔ i < Quad.rounds V j ∧ a (run f i) ≠ none := by
    rw [Quad.good,Finset.mem_filter,Finset.mem_range]; simp [a,history,f]
  have e := minimal (advance f) a _ (run_step f) _ _ hs
  unfold Quad.choose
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

/-- Form the next prefix by adding one signed coefficient on the mask.
The previous residual reply determines both the sign and the mask. -/
theorem extendF [Nonempty V] {z : V → ℝ} (hz : Prob z) (r : ℕ) (p : V × V) :
    let D := trial A τ Q z r
    let R := D.R A
    let v := rect R (Q R)
    let c := if |v| ≤ 2*τ then 0 else (if 0 ≤ v then τ else -τ)/4
    (trial A τ Q z (r+1)).F p = D.F p + if inside (Q R) p then c else 0 := by
  dsimp only
  have e := trial_step A τ Q hz r
  let f := fun k : ℕ => if inside (Oracle.chosen A (weights z) τ Q k) p then Oracle.coeff A (weights z) τ Q k else 0
  change (∑ i : Fin (r+1), f i.val) = _
  rw [Fin.sum_univ_castSucc]
  simp only [f,Fin.val_castSucc,Fin.val_last,e.1,e.2]
  rfl

end GraphRegularity.Cost
