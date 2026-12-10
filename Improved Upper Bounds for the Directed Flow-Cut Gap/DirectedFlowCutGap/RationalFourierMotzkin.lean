import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import DirectedFlowCutGap.RationalEliminationScalarBounds

/-! Exact feasibility for rational affine inequalities. Eliminating the first
coordinate pairs each lower bound with each upper bound. Back-substitution
chooses a rational endpoint of the interval of allowed values. -/
namespace DirectedFlowCutGap.RationalFourierMotzkin

structure Row (n : ℕ) where
  coeff : Fin n → ℚ
  constant : ℚ

def Row.eval {K : Type*} [Field K] {n : ℕ} (r : Row n) (x : Fin n → K) : K :=
  (r.constant : K)+∑ i, (r.coeff i : K)*x i

def Satisfies {K : Type*} [Field K] [LE K] {n : ℕ} (rows : List (Row n)) (x : Fin n → K) : Prop :=
  ∀ r ∈ rows, 0 ≤ r.eval x

def Row.tail {n : ℕ} (r : Row (n+1)) : Row n :=
  ⟨Fin.tail r.coeff,r.constant⟩

def Row.endpoint {n : ℕ} (r : Row (n+1)) : Row n :=
  ⟨fun i => -r.tail.coeff i/r.coeff 0,-r.tail.constant/r.coeff 0⟩

def Row.sub {n : ℕ} (r s : Row n) : Row n :=
  ⟨fun i => r.coeff i-s.coeff i,r.constant-s.constant⟩

/-- Materialize each projected row once so the next elimination cannot
re-evaluate a tree of older rational coefficients. -/
private def Row.store {n : ℕ} (r : Row n) : Row n :=
  let coefficients := Vector.ofFn r.coeff
  ⟨coefficients.get,r.constant⟩

private theorem store_value {n : ℕ} (r : Row n) : r.store=r := by
  cases r with
  | mk coeff constant =>
    have same : (Vector.ofFn coeff).get=coeff := by
      funext i
      change (Vector.ofFn coeff)[i.val]=coeff i
      exact Vector.getElem_ofFn i.isLt
    simp only [Row.store,same]

private theorem eval_cons {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (r : Row (n+1)) (a : K) (x : Fin n → K) :
    r.eval (Fin.cons a x) = (r.coeff 0 : K)*a+r.tail.eval x := by
  simp only [Row.eval,Row.tail,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,Fin.tail]
  ac_rfl

private theorem eval_endpoint {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (r : Row (n+1)) (x : Fin n → K) : r.endpoint.eval x = -(r.tail.eval x)/(r.coeff 0 : K) := by
  simp only [Row.eval,Row.endpoint,Rat.cast_div,Rat.cast_neg]
  simp only [div_eq_mul_inv,neg_add,add_mul,← Finset.sum_neg_distrib,Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem eval_sub {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (r s : Row n) (x : Fin n → K) : (r.sub s).eval x = r.eval x-s.eval x := by
  simp only [Row.eval,Row.sub,Rat.cast_sub,sub_mul,Finset.sum_sub_distrib]
  ring

private theorem lower_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {n : ℕ}
    (r : Row (n+1)) (h : 0 < r.coeff 0) (a : K) (x : Fin n → K) :
    0 ≤ r.eval (Fin.cons a x) ↔ r.endpoint.eval x ≤ a := by
  have pos : 0 < (r.coeff 0 : K) := Rat.cast_pos.mpr h
  rw [eval_cons,eval_endpoint,div_le_iff₀ pos]
  rw [mul_comm a]
  constructor <;> intro h <;> linarith only [h]

private theorem upper_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {n : ℕ}
    (r : Row (n+1)) (h : r.coeff 0 < 0) (a : K) (x : Fin n → K) :
    0 ≤ r.eval (Fin.cons a x) ↔ a ≤ r.endpoint.eval x := by
  have neg : (r.coeff 0 : K) < 0 := Rat.cast_lt_zero.mpr h
  rw [eval_cons,eval_endpoint,le_div_iff_of_neg neg,mul_comm a]
  constructor <;> intro h <;> linarith only [h]

def equalRows {n : ℕ} (rows : List (Row (n+1))) := rows.filter fun r => r.coeff 0 = 0
def lowerRows {n : ℕ} (rows : List (Row (n+1))) := rows.filter fun r => 0 < r.coeff 0
def upperRows {n : ℕ} (rows : List (Row (n+1))) := rows.filter fun r => r.coeff 0 < 0

private theorem mem_equalRows {n : ℕ} {rows : List (Row (n+1))} {r : Row (n+1)} :
    r ∈ equalRows rows ↔ r ∈ rows ∧ r.coeff 0=0 := by simp [equalRows]

private theorem mem_lowerRows {n : ℕ} {rows : List (Row (n+1))} {r : Row (n+1)} :
    r ∈ lowerRows rows ↔ r ∈ rows ∧ 0<r.coeff 0 := by simp [lowerRows]

private theorem mem_upperRows {n : ℕ} {rows : List (Row (n+1))} {r : Row (n+1)} :
    r ∈ upperRows rows ↔ r ∈ rows ∧ r.coeff 0<0 := by simp [upperRows]

def reduce {n : ℕ} (rows : List (Row (n+1))) : List (Row n) :=
  (equalRows rows).map (fun r => r.tail.store) ++ (lowerRows rows).flatMap fun l =>
    let low := l.endpoint.store
    (upperRows rows).map fun u => (u.endpoint.sub low).store

private theorem reduce_sound {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {n : ℕ}
    (rows : List (Row (n+1))) (a : K) (x : Fin n → K) (h : Satisfies rows (Fin.cons a x)) :
    Satisfies (reduce rows) x := by
  intro r mem
  simp only [reduce,store_value,List.mem_append,List.mem_map,List.mem_flatMap] at mem
  rcases mem with ⟨eq,he,rfl⟩ | ⟨l,hl,u,hu,rfl⟩
  · obtain ⟨he,zero⟩ := mem_equalRows.mp he
    simpa only [eval_cons,zero,Rat.cast_zero,zero_mul,zero_add] using h eq he
  · obtain ⟨hl,pl⟩ := mem_lowerRows.mp hl
    obtain ⟨hu,pu⟩ := mem_upperRows.mp hu
    rw [eval_sub,sub_nonneg]
    exact ((lower_iff l pl a x).mp (h l hl)).trans ((upper_iff u pu a x).mp (h u hu))

def choose (lower upper : List ℚ) : ℚ :=
  lower.max?.getD (upper.min?.getD 0)

private theorem choose_spec (lower upper : List ℚ)
    (ordered : ∀ l ∈ lower, ∀ u ∈ upper, l ≤ u) :
    (∀ l ∈ lower, l ≤ choose lower upper) ∧ (∀ u ∈ upper, choose lower upper ≤ u) := by
  cases hl : lower.max? with
  | some l =>
    have top := List.max?_eq_some_iff.mp hl
    exact ⟨by simpa only [choose,hl,Option.getD_some] using top.2,
      fun u h => by simpa only [choose,hl,Option.getD_some] using ordered l top.1 u h⟩
  | none =>
    have empty := List.max?_eq_none_iff.mp hl
    constructor
    · simp [empty]
    · cases hu : upper.min? with
      | none => simp [List.min?_eq_none_iff.mp hu]
      | some u => simpa only [choose,hl,hu,Option.getD_none,Option.getD_some] using (List.min?_eq_some_iff.mp hu).2

def extend {n : ℕ} (rows : List (Row (n+1))) (x : Fin n → ℚ) : Fin (n+1) → ℚ :=
  let lower := (lowerRows rows).map fun r => r.endpoint.eval x
  let upper := (upperRows rows).map fun r => r.endpoint.eval x
  Fin.cons (choose lower upper) x

private theorem extend_sound {n : ℕ} (rows : List (Row (n+1))) (x : Fin n → ℚ)
    (h : Satisfies (reduce rows) x) : Satisfies rows (extend rows x) := by
  let lower := (lowerRows rows).map fun r => r.endpoint.eval x
  let upper := (upperRows rows).map fun r => r.endpoint.eval x
  have cross : ∀ l ∈ lower, ∀ u ∈ upper, l ≤ u := by
    intro l hl u hu
    obtain ⟨lo,hlo,rfl⟩ := List.mem_map.mp hl
    obtain ⟨up,hup,rfl⟩ := List.mem_map.mp hu
    have pair := h (up.endpoint.sub lo.endpoint) (by
      simp only [reduce,store_value,List.mem_append,List.mem_flatMap,List.mem_map]
      exact Or.inr ⟨lo,hlo,up,hup,rfl⟩)
    rwa [eval_sub,sub_nonneg] at pair
  have between := choose_spec lower upper cross
  intro r hr
  change 0 ≤ r.eval (Fin.cons (choose lower upper) x)
  rcases lt_trichotomy (r.coeff 0) 0 with neg | zero | pos
  · exact (upper_iff r neg ..).mpr (between.2 _ (List.mem_map.mpr ⟨r,mem_upperRows.mpr ⟨hr,neg⟩,rfl⟩))
  · have tail := h r.tail (by
      simp only [reduce,store_value,List.mem_append,List.mem_map]
      exact Or.inl ⟨r,mem_equalRows.mpr ⟨hr,zero⟩,rfl⟩)
    simpa only [eval_cons,zero,Rat.cast_zero,zero_mul,zero_add] using tail
  · exact (lower_iff r pos ..).mpr (between.1 _ (List.mem_map.mpr ⟨r,mem_lowerRows.mpr ⟨hr,pos⟩,rfl⟩))

private def extendStored {n : ℕ} (rows : List (Row (n+1))) (x : Vector ℚ n) : Vector ℚ (n+1) :=
  let head := extend rows x.get 0
  Vector.ofFn (Fin.cons (α := fun _ => ℚ) head x.get)

private theorem extendStored_value {n : ℕ} (rows : List (Row (n+1))) (x : Vector ℚ n) :
    (extendStored rows x).get=extend rows x.get := by
  funext i
  change (Vector.ofFn (Fin.cons (α := fun _ => ℚ) (extend rows x.get 0) x.get))[i.val]=_
  rw [Vector.getElem_ofFn]
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · rfl

/-- Store the reconstructed coordinates at each step. A subsequent lookup
uses the stored value without solving the same tail system again. -/
private def solveStored : (n : ℕ) → List (Row n) → Option (Vector ℚ n)
  | 0,rows => if rows.all (fun r => 0 ≤ r.constant) then some #v[] else none
  | n+1,rows => (solveStored n (reduce rows)).map (extendStored rows)

def solve (n : ℕ) (rows : List (Row n)) : Option (Fin n → ℚ) :=
  (solveStored n rows).map Vector.get

theorem solve_zero (rows : List (Row 0)) :
    solve 0 rows = if rows.all (fun r => 0 ≤ r.constant) then some Fin.elim0 else none := by
  unfold solve solveStored
  split
  · simp only [Option.map_some,Option.some.injEq]
    funext i
    exact Fin.elim0 i
  · rfl

theorem solve_step {n : Nat} (rows : List (Row (n+1))) :
    solve (n+1) rows = (solve n (reduce rows)).map (extend rows) := by
  simp only [solve,solveStored,Option.map_map,Function.comp_def,extendStored_value]

theorem reduce_unstored {n : Nat} (rows : List (Row (n+1))) :
    reduce rows = (equalRows rows).map Row.tail ++ (lowerRows rows).flatMap fun l =>
      (upperRows rows).map fun u => u.endpoint.sub l.endpoint := by
  simp only [reduce,store_value]

private theorem solveStored_sound {n : ℕ} (rows : List (Row n)) (x : Vector ℚ n)
    (h : solveStored n rows=some x) : Satisfies rows x.get := by
  induction n with
  | zero =>
    simp only [solveStored] at h
    split at h
    · rename_i ready
      intro r hr
      have holds := List.all_eq_true.mp ready r hr
      simpa [Row.eval] using holds
    · contradiction
  | succ n ih =>
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [extendStored_value]
    exact extend_sound rows y.get (ih (reduce rows) y hy)

theorem solve_sound {n : ℕ} (rows : List (Row n)) (x : Fin n → ℚ) (h : solve n rows=some x) :
    Satisfies rows x := by
  obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp h
  exact solveStored_sound rows v hv

private theorem solveStored_complete {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {n : ℕ}
    (rows : List (Row n)) (x : Fin n → K) (h : Satisfies rows x) : (solveStored n rows).isSome := by
  induction n with
  | zero =>
    have all : rows.all (fun r => 0 ≤ r.constant)=true := List.all_eq_true.mpr fun r hr => by
      have holds := h r hr
      simp only [Row.eval,Finset.univ_eq_empty,Finset.sum_empty,add_zero,Rat.cast_nonneg] at holds
      simpa only [decide_eq_true_eq] using holds
    simp only [solveStored,all,ite_true,Option.isSome_some]
  | succ n ih =>
    have tail : Satisfies (reduce rows) (Fin.tail x) :=
      reduce_sound rows (x 0) (Fin.tail x) (by simpa only [Fin.cons_self_tail] using h)
    simpa only [solveStored,Option.isSome_map] using ih (reduce rows) (Fin.tail x) tail

theorem solve_complete {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {n : ℕ}
    (rows : List (Row n)) (x : Fin n → K) (h : Satisfies rows x) : (solve n rows).isSome := by
  simpa only [solve,Option.isSome_map] using solveStored_complete rows x h

theorem rational_to_real {n : ℕ} (rows : List (Row n)) (x : Fin n → ℚ) (h : Satisfies rows x) :
    Satisfies rows (fun i => (x i : ℝ)) := by
  intro r hr
  have holds : 0 ≤ r.eval x := h r hr
  simpa only [Row.eval,Rat.cast_id,Rat.cast_add,Rat.cast_sum,Rat.cast_mul] using
    (Rat.cast_nonneg.mpr holds : (0 : ℝ) ≤ ((r.eval x : ℚ) : ℝ))

/-! A nonnegative objective is the last retained coordinate. Project all
other coordinates, select its smallest permitted value, and reconstruct
the eliminated variables with the same exact rational extension. -/

private def lastProjection : (n : ℕ) → List (Row (n+1)) → List (Row 1)
  | 0,rows => rows
  | n+1,rows => lastProjection n (reduce rows)

private def point {K : Type*} (q : K) : Fin 1 → K := fun _ => q

private theorem lastProjection_complete {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (n : ℕ) (rows : List (Row (n+1))) (x : Fin (n+1) → K) (valid : Satisfies rows x) :
    Satisfies (lastProjection n rows) (point (x (Fin.last n))) := by
  induction n with
  | zero =>
    have same : point (x (Fin.last 0))=x := by
      funext i
      have unique : i=Fin.last 0 := Fin.ext (by have inside := i.isLt; change i.val<1 at inside; omega)
      exact congrArg x unique.symm
    simpa only [lastProjection,same] using valid
  | succ n ih =>
    have smaller := reduce_sound rows (x 0) (Fin.tail x) (by simpa only [Fin.cons_self_tail] using valid)
    change Satisfies (lastProjection n (reduce rows)) (point (x (Fin.last n).succ))
    exact ih (reduce rows) (Fin.tail x) smaller

private def restoreLast : (n : ℕ) → List (Row (n+1)) → Vector ℚ 1 → Vector ℚ (n+1)
  | 0,_,remaining => remaining
  | n+1,rows,remaining => extendStored rows (restoreLast n (reduce rows) remaining)

private theorem restoreLast_sound (n : ℕ) (rows : List (Row (n+1))) (q : Vector ℚ 1)
    (valid : Satisfies (lastProjection n rows) q.get) :
    Satisfies rows (restoreLast n rows q).get ∧ (restoreLast n rows q).get (Fin.last n)=q.get 0 := by
  induction n with
  | zero => exact ⟨valid,rfl⟩
  | succ n ih =>
    let next := restoreLast n (reduce rows) q
    obtain ⟨good,unchanged⟩ := ih (reduce rows) valid
    change Satisfies rows (extendStored rows next).get ∧
      (extendStored rows next).get (Fin.last n).succ=q.get 0
    rw [extendStored_value]
    exact ⟨extend_sound rows next.get good,unchanged⟩

private def positiveEndpoints (rows : List (Row 1)) : List ℚ :=
  (lowerRows rows).map fun r => -r.constant/r.coeff 0

private def leastPoint (rows : List (Row 1)) : ℚ :=
  max 0 ((positiveEndpoints rows).max?.getD 0)

private theorem eval_point {K : Type*} [Field K] (r : Row 1) (q : K) :
    r.eval (point q)=(r.constant : K)+(r.coeff 0 : K)*q := by
  simp only [Row.eval,Fin.sum_univ_one,point]

private theorem all_endpoints_le {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (rows : List (Row 1)) (q : K) (valid : Satisfies rows (point q)) :
    ∀ b∈positiveEndpoints rows, (b : K)≤q := by
  intro b member
  obtain ⟨r,inside,rfl⟩ := List.mem_map.mp member
  obtain ⟨within,pos⟩ := mem_lowerRows.mp inside
  have equation := valid r within
  rw [eval_point] at equation
  simp only [Rat.cast_div,Rat.cast_neg]
  apply (div_le_iff₀ (Rat.cast_pos.mpr pos)).mpr
  linarith only [equation]

private theorem least_le {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (rows : List (Row 1)) (q : K) (nonneg : 0≤q) (valid : Satisfies rows (point q)) :
    (leastPoint rows : K)≤q := by
  have endpoints := all_endpoints_le rows q valid
  unfold leastPoint
  rw [Rat.cast_max,Rat.cast_zero]
  apply max_le nonneg
  cases hm : (positiveEndpoints rows).max? with
  | none => simpa only [hm,Option.getD_none,Rat.cast_zero] using nonneg
  | some p => simpa only [hm,Option.getD_some] using endpoints p (List.max?_eq_some_iff.mp hm).1

private theorem endpoint_reached (rows : List (Row 1)) (b : ℚ) (inside : b∈positiveEndpoints rows) :
    b≤leastPoint rows := by
  unfold leastPoint
  cases h : (positiveEndpoints rows).max? with
  | none =>
    rw [List.max?_eq_none_iff.mp h] at inside
    exact (List.not_mem_nil inside).elim
  | some top =>
    exact ((List.max?_eq_some_iff.mp h).2 b inside).trans (le_max_right _ _)

private theorem least_valid {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (rows : List (Row 1)) (q : K) (nonnegative : 0≤q) (valid : Satisfies rows (point q)) :
    Satisfies rows (point (leastPoint rows)) := by
  intro r within
  simp only [eval_point,Rat.cast_id]
  by_cases pos : 0<r.coeff 0
  · have endpoint := endpoint_reached rows (-r.constant/r.coeff 0)
      (List.mem_map.mpr ⟨r,mem_lowerRows.mpr ⟨within,pos⟩,rfl⟩)
    have bound := (div_le_iff₀ pos).mp endpoint
    rw [mul_comm] at bound
    linarith only [bound]
  · have qValid := valid r within
    rw [eval_point] at qValid
    have nonpos : (r.coeff 0 : K)≤0 := Rat.cast_nonpos.mpr (le_of_not_gt pos)
    have next := mul_le_mul_of_nonpos_left (least_le rows q nonnegative valid) nonpos
    have cast : (0 : K)≤(r.constant : K)+(r.coeff 0 : K)*(leastPoint rows : K) := by linarith only [qValid,next]
    have casted : (0 : K)≤((r.constant+r.coeff 0*leastPoint rows : ℚ) : K) := by
      rw [Rat.cast_add,Rat.cast_mul]
      exact cast
    exact Rat.cast_nonneg.mp casted

def minimizeLast (n : ℕ) (rows : List (Row (n+1))) : Option (ℚ × (Fin (n+1) → ℚ)) :=
  let projected := lastProjection n rows
  let q := leastPoint projected
  if projected.all (fun r => 0≤r.eval (point q)) then
    let x := restoreLast n rows (Vector.ofFn (point q))
    some (q,x.get)
  else none

theorem minimizeLast_sound (n : ℕ) (rows : List (Row (n+1))) {q : ℚ} {y : Fin (n+1) → ℚ}
    (returned : minimizeLast n rows=some (q,y)) :
    0≤q ∧ y (Fin.last n)=q ∧ Satisfies rows y := by
  unfold minimizeLast at returned
  dsimp only at returned
  split at returned
  · rename_i checked
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj returned)
    let q := leastPoint (lastProjection n rows)
    let v := Vector.ofFn (point q)
    have actual : v.get=point q := by funext i; exact Vector.getElem_ofFn i.isLt
    have valid : Satisfies (lastProjection n rows) v.get := by
      rw [actual]
      intro r within
      exact decide_eq_true_eq.mp (List.all_eq_true.mp checked r within)
    obtain ⟨yes,last⟩ := restoreLast_sound n rows v valid
    rw [actual] at last
    exact ⟨le_max_left _ _,last,yes⟩
  · cases returned

theorem minimizeLast_optimal {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (n : ℕ) (rows : List (Row (n+1))) {q : ℚ} {y : Fin (n+1) → ℚ}
    (returned : minimizeLast n rows=some (q,y)) (x : Fin (n+1) → K)
    (nonnegative : 0≤x (Fin.last n)) (valid : Satisfies rows x) : (q : K)≤x (Fin.last n) := by
  unfold minimizeLast at returned
  dsimp only at returned
  split at returned
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj returned)
    exact least_le _ _ nonnegative (lastProjection_complete n rows x valid)
  · cases returned

theorem minimizeLast_complete {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (n : ℕ) (rows : List (Row (n+1))) (x : Fin (n+1) → K)
    (nonnegative : 0≤x (Fin.last n)) (valid : Satisfies rows x) :
    (minimizeLast n rows).isSome := by
  have possible := least_valid _ _ nonnegative (lastProjection_complete n rows x valid)
  have checked : (lastProjection n rows).all (fun r => 0≤r.eval (point (leastPoint (lastProjection n rows)))) := by
    apply List.all_eq_true.mpr
    intro r within
    exact decide_eq_true_eq.mpr (possible r within)
  simp only [minimizeLast,checked,ite_true,Option.isSome_some]

private structure RowPartition (n : Nat) where
  equal : List (Row (n+1))
  lower : List (Row (n+1))
  upper : List (Row (n+1))

private def partition {n : Nat} : List (Row (n+1)) → RowPartition n
  | [] => ⟨[],[],[]⟩
  | r::rows =>
    let rest := partition rows
    let pivot := r.coeff 0
    if pivot = 0 then { rest with equal := r::rest.equal }
    else if 0 < pivot then { rest with lower := r::rest.lower }
    else { rest with upper := r::rest.upper }

private theorem partition_spec {n : Nat} (rows : List (Row (n+1))) :
    (partition rows).equal = equalRows rows ∧
    (partition rows).lower = lowerRows rows ∧ (partition rows).upper = upperRows rows := by
  induction rows with
  | nil => simp [partition,equalRows,lowerRows,upperRows]
  | cons r rows ih =>
    obtain ⟨eqRows,loRows,hiRows⟩ := ih
    simp only [equalRows,lowerRows,upperRows] at eqRows loRows hiRows
    rcases lt_trichotomy (r.coeff 0) 0 with neg | zero | pos
    · simp [partition,equalRows,lowerRows,upperRows,neg,ne_of_lt neg,not_lt_of_gt neg,
        eqRows,loRows,hiRows]
    · simp [partition,equalRows,lowerRows,upperRows,zero,eqRows,loRows,hiRows]
    · simp [partition,equalRows,lowerRows,upperRows,pos,ne_of_gt pos,not_lt_of_gt pos,
        eqRows,loRows,hiRows]

private structure Projection (n : Nat) where
  rows : List (Row n)
  lower : List (Row n)
  upper : List (Row n)
  work : Nat

/-! Store the endpoint coefficients once and reuse the stored endpoints in
both the lower-upper pairs and back-substitution. Rational arithmetic and
indexed cell operations each have a primitive allowance in this ledger. -/
private def project {n : Nat} (rows : List (Row (n+1))) : Projection n :=
  let classified := partition rows
  let equal := classified.equal.map (fun r => r.tail.store)
  let lower := classified.lower.map (fun r => r.endpoint.store)
  let upper := classified.upper.map (fun r => r.endpoint.store)
  let paired := lower.flatMap fun l => upper.map (fun u => (u.sub l).store)
  let counted := 8*rows.length + (n+3)*equal.length +
    (3*n+6)*(lower.length+upper.length) + (2*n+5)*paired.length + 4
  ⟨equal++paired,lower,upper,counted⟩

private theorem project_rows {n : Nat} (rows : List (Row (n+1))) :
    (project rows).rows = reduce rows := by
  obtain ⟨eqRows,loRows,hiRows⟩ := partition_spec rows
  simp only [project,reduce,eqRows,loRows,hiRows,List.flatMap_map,List.map_map,
    Function.comp_def,store_value]

private def restore {n : Nat} (projection : Projection n) (x : Vector ℚ n) : Vector ℚ (n+1) :=
  let lower := projection.lower.map (fun r => r.eval x.get)
  let upper := projection.upper.map (fun r => r.eval x.get)
  let head := choose lower upper
  Vector.ofFn (Fin.cons (α := fun _ => ℚ) head x.get)

private theorem restore_value {n : Nat} (rows : List (Row (n+1))) (x : Vector ℚ n) :
    restore (project rows) x = extendStored rows x := by
  obtain ⟨_,loRows,hiRows⟩ := partition_spec rows
  simp only [restore,project,extendStored,extend,Fin.cons_zero,loRows,hiRows,
    List.map_map,Function.comp_def,store_value]

private def restoreWork {n : Nat} (projection : Projection n) : Nat :=
  (2*n+5)*(projection.lower.length+projection.upper.length)+n+4

private def testConstants : List (Row 0) → Bool × Nat
  | [] => (true,1)
  | r::rows =>
    if 0 ≤ r.constant then
      let tail := testConstants rows
      (tail.1,tail.2+2)
    else (false,2)

private theorem testConstants_value (rows : List (Row 0)) :
    (testConstants rows).1 = rows.all (fun r => 0 ≤ r.constant) := by
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    by_cases positive : 0 ≤ r.constant <;> simp [testConstants,positive,ih]

private theorem testConstants_paid (rows : List (Row 0)) :
    (testConstants rows).2 ≤ 2*rows.length+1 := by
  induction rows with
  | nil => simp [testConstants]
  | cons r rows ih =>
    unfold testConstants
    split <;> simp only [List.length_cons,Nat.mul_add,Nat.mul_one] <;> omega

private def solveCountedStored : (n : Nat) → List (Row n) → Option (Vector ℚ n) × Nat
  | 0,rows =>
    let done := testConstants rows
    (if done.1 then some #v[] else none,done.2)
  | n+1,rows =>
    let projected := project rows
    let tail := solveCountedStored n projected.rows
    match tail.1 with
    | none => (none,projected.work+tail.2+1)
    | some x => (some (restore projected x),projected.work+tail.2+restoreWork projected+1)

/-- Compute the same feasible point as `solve` and record the reached
projection and back-substitution work. -/
def solveCounted (n : Nat) (rows : List (Row n)) : Option (Fin n → ℚ) × Nat :=
  let found := solveCountedStored n rows
  (found.1.map Vector.get, found.2)

private theorem solveCountedStored_value (n : Nat) (rows : List (Row n)) :
    (solveCountedStored n rows).1 = solveStored n rows := by
  induction n with
  | zero => simp only [solveCountedStored,solveStored,testConstants_value]
  | succ n ih =>
    simp only [solveCountedStored,solveStored,project_rows,ih]
    cases solveStored n (reduce rows) with
    | none => rfl
    | some x => simp only [restore_value,Option.map_some]

theorem solveCounted_value (n : Nat) (rows : List (Row n)) :
    (solveCounted n rows).1 = solve n rows := by
  simp only [solveCounted,solve,solveCountedStored_value]

private theorem partition_length {n : Nat} (rows : List (Row (n+1))) :
    (partition rows).equal.length + (partition rows).lower.length + (partition rows).upper.length =
      rows.length := by
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    simp only [partition,List.length_cons]
    split
    · simp only [List.length_cons]
      omega
    · split <;> simp only [List.length_cons] <;> omega

private theorem pairs_length {n : Nat} (lower upper : List (Row n)) :
    (lower.flatMap fun l => upper.map (fun u => (u.sub l).store)).length =
      lower.length*upper.length := by
  induction lower with
  | nil => simp
  | cons l ls ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

private theorem project_counts {n : Nat} (rows : List (Row (n+1))) :
    (project rows).rows.length ≤ rows.length+rows.length*rows.length ∧
    (project rows).lower.length+(project rows).upper.length ≤ rows.length := by
  have total := partition_length rows
  have pairs : (partition rows).lower.length*(partition rows).upper.length ≤ rows.length*rows.length :=
    Nat.mul_le_mul (by omega) (by omega)
  simp only [project,List.length_append,List.length_map,pairs_length]
  exact ⟨Nat.add_le_add (by omega) pairs,by omega⟩

private def projectionBudget (n m : Nat) : Nat :=
  8*m+(n+3)*m+(3*n+6)*m+(2*n+5)*(m*m)+4

private theorem project_paid {n : Nat} (rows : List (Row (n+1))) :
    (project rows).work ≤ projectionBudget n rows.length := by
  have count := partition_length rows
  have pairs : (partition rows).lower.length*(partition rows).upper.length ≤ rows.length*rows.length :=
    Nat.mul_le_mul (by omega) (by omega)
  simp only [project,List.length_map,pairs_length,projectionBudget]
  have equalFee := Nat.mul_le_mul_left (n+3) (show (partition rows).equal.length ≤ rows.length by omega)
  have endpointsFee := Nat.mul_le_mul_left (3*n+6)
    (show (partition rows).lower.length+(partition rows).upper.length ≤ rows.length by omega)
  have pairsFee := Nat.mul_le_mul_left (2*n+5) pairs
  omega

private def restoreBudget (n m : Nat) : Nat := (2*n+5)*m+n+4

private theorem restore_paid {n : Nat} (rows : List (Row (n+1))) :
    restoreWork (project rows) ≤ restoreBudget n rows.length := by
  unfold restoreWork restoreBudget
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ (project_counts rows).2) _) _

/-- Reserve for an elimination with an arbitrary initial row count. Each
next layer can have as many rows as the preceding count plus its square. -/
def solveBudget : Nat → Nat → Nat
  | 0,m => 2*m+1
  | n+1,m => projectionBudget n m + restoreBudget n m + 1 + solveBudget n (m+m*m)

theorem solveBudget_mono (n : Nat) {m M : Nat} (rows : m ≤ M) :
    solveBudget n m ≤ solveBudget n M := by
  induction n generalizing m M with
  | zero => simp only [solveBudget]; gcongr
  | succ n ih =>
    have next := ih (Nat.add_le_add rows (Nat.mul_le_mul rows rows))
    unfold solveBudget projectionBudget restoreBudget
    gcongr

theorem solveBudget_dimension {n N : Nat} (dimension : n ≤ N) (m : Nat) :
    solveBudget n m ≤ solveBudget N m := by
  apply monotone_nat_of_le_succ _ dimension
  intro k
  change solveBudget k m ≤ projectionBudget k m+restoreBudget k m+1+solveBudget k (m+m*m)
  exact (solveBudget_mono k (Nat.le_add_right _ _)).trans (Nat.le_add_left _ _)

private theorem solveCountedStored_paid (n : Nat) (rows : List (Row n)) :
    (solveCountedStored n rows).2 ≤ solveBudget n rows.length := by
  induction n with
  | zero => exact testConstants_paid rows
  | succ n ih =>
    let projected := project rows
    let tail := solveCountedStored n projected.rows
    have tailFee : tail.2 ≤ solveBudget n (rows.length+rows.length*rows.length) :=
      (ih projected.rows).trans (solveBudget_mono n (project_counts rows).1)
    have leftFee : projected.work ≤ projectionBudget n rows.length := project_paid rows
    have rightFee : restoreWork projected ≤ restoreBudget n rows.length := restore_paid rows
    change (match tail.1 with
      | none => ((none : Option (Vector ℚ (n+1))),projected.work+tail.2+1)
      | some x => (some (restore projected x),projected.work+tail.2+restoreWork projected+1)).2 ≤ _
    simp only [solveBudget]
    cases tail.1 <;> dsimp only <;> omega

theorem solveCounted_paid (n : Nat) (rows : List (Row n)) :
    (solveCounted n rows).2 ≤ solveBudget n rows.length :=
  solveCountedStored_paid n rows

open RationalEliminationScalarBounds (Bounded)

/-- Bound the stored normalized coefficients and constants of an affine row. -/
def Row.Bounded {n : Nat} (a : Nat) (r : Row n) : Prop :=
  RationalEliminationScalarBounds.Bounded a r.constant ∧
    ∀ i, RationalEliminationScalarBounds.Bounded a (r.coeff i)

private theorem endpoint_bounded {n a : Nat} {r : Row (n+1)} (h : r.Bounded a) :
    r.endpoint.Bounded (a*a) :=
  ⟨h.1.neg.div (h.2 0),fun i => (h.2 i.succ).neg.div (h.2 0)⟩

private theorem tail_bounded {n a : Nat} {r : Row (n+1)} (h : r.Bounded a) : r.tail.Bounded a :=
  ⟨h.1,fun i => h.2 i.succ⟩

private theorem sub_bounded {n a b : Nat} {r s : Row n} (h : r.Bounded a) (j : s.Bounded b) :
    (r.sub s).Bounded (2*(a*b)) :=
  ⟨h.1.sub j.1,fun i => (h.2 i).sub (j.2 i)⟩

private theorem row_mono {n a b : Nat} {r : Row n} (h : r.Bounded a) (j : a ≤ b) : r.Bounded b :=
  ⟨h.1.mono j,fun i => (h.2 i).mono j⟩

/-- One projection divides by the pivot and subtracts a lower endpoint
from an upper endpoint. Zero-pivot rows keep their old entries. -/
def projectionMagnitude (a : Nat) : Nat := 2*((a*a)*(a*a))

private theorem projectionMagnitude_ge {a : Nat} (positive : 0 < a) : a ≤ projectionMagnitude a := by
  have square : a ≤ a*a := Nat.le_mul_of_pos_right a positive
  have fourth : a*a ≤ (a*a)*(a*a) := Nat.le_mul_of_pos_right _ (Nat.mul_pos positive positive)
  exact square.trans (fourth.trans (by unfold projectionMagnitude; omega))

private theorem projected_bounded {n a : Nat} (positive : 0 < a) (rows : List (Row (n+1)))
    (inside : ∀ r ∈ rows, r.Bounded a) :
    ∀ r ∈ (project rows).rows, r.Bounded (projectionMagnitude a) := by
  intro r present
  rw [project_rows] at present
  simp only [reduce,store_value,List.mem_append,List.mem_map,List.mem_flatMap] at present
  rcases present with ⟨row,member,rfl⟩ | ⟨l,member,u,other,rfl⟩
  · exact row_mono (tail_bounded (inside row (mem_equalRows.mp member).1)) (projectionMagnitude_ge positive)
  · exact sub_bounded (endpoint_bounded (inside u (mem_upperRows.mp other).1))
      (endpoint_bounded (inside l (mem_lowerRows.mp member).1))

private theorem sum_bounded {α : Type*} {a : Nat} (s : Finset α) (f : α → ℚ)
    (each : ∀ i ∈ s, Bounded a (f i)) : Bounded ((2*a)^s.card) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.card_empty,pow_zero,Finset.sum_empty]; exact RationalEliminationScalarBounds.zero (by decide)
  | @insert i s absent ih =>
    rw [Finset.card_insert_of_notMem absent,Finset.sum_insert absent,pow_succ']
    have bound := (each i (Finset.mem_insert_self i s)).add (ih (fun j hj => each j (Finset.mem_insert_of_mem hj)))
    exact bound.mono (by rw [Nat.mul_assoc])

private def evaluationMagnitude (n a b : Nat) : Nat := (2*(a*b))^(n+1)

private theorem evaluationMagnitude_pos {n a b : Nat} (aPos : 0 < a) (bPos : 0 < b) :
    0 < evaluationMagnitude n a b :=
  Nat.pow_pos (Nat.mul_pos (by decide) (Nat.mul_pos aPos bPos))

private theorem evaluationMagnitude_ge {n a b : Nat} (aPos : 0 < a) (bPos : 0 < b) :
    b ≤ evaluationMagnitude n a b := by
  unfold evaluationMagnitude
  rw [pow_succ']
  have toProduct := Nat.le_mul_of_pos_left b aPos
  have double : a*b ≤ 2*(a*b) := by omega
  exact toProduct.trans (double.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.mul_pos (by decide) (Nat.mul_pos aPos bPos)))))

private theorem eval_bounded {n a b : Nat} {r : Row n} {x : Fin n → ℚ}
    (h : r.Bounded a) (pos : 0 < b) (j : ∀ i, Bounded b (x i)) :
    Bounded (evaluationMagnitude n a b) (r.eval x) := by
  change Bounded _ (r.constant + ∑ i : Fin n, r.coeff i*x i)
  have constant : Bounded (a*b) r.constant := h.1.mono (Nat.le_mul_of_pos_right _ pos)
  have sum := sum_bounded (a := a*b) Finset.univ
    (fun i : Fin n => r.coeff i*x i) (fun i _ => (h.2 i).mul (j i))
  simp only [Finset.card_univ,Fintype.card_fin] at sum
  simpa only [evaluationMagnitude,pow_succ',Nat.mul_assoc] using constant.add sum

private theorem choose_bounded {a : Nat} (positive : 0 < a) (lower upper : List ℚ)
    (left : ∀ q ∈ lower, Bounded a q) (right : ∀ q ∈ upper, Bounded a q) :
    Bounded a (choose lower upper) := by
  unfold choose
  cases h : lower.max? with
  | some q => exact left q (List.max?_eq_some_iff.mp h).1
  | none =>
    simp only [Option.getD_none]
    cases h : upper.min? with
    | some q => exact right q (List.min?_eq_some_iff.mp h).1
    | none => exact RationalEliminationScalarBounds.zero positive

private theorem restored_bounded {n a b : Nat} (positive : 0 < a) (pointPos : 0 < b)
    (rows : List (Row (n+1))) (inside : ∀ r ∈ rows, r.Bounded a)
    (x : Vector ℚ n) (point : ∀ i, Bounded b (x.get i)) :
    ∀ i, Bounded (evaluationMagnitude n (a*a) b) ((restore (project rows) x).get i) := by
  rw [restore_value,extendStored_value]
  let lower := (lowerRows rows).map fun r => r.endpoint.eval x.get
  let upper := (upperRows rows).map fun r => r.endpoint.eval x.get
  have head : Bounded (evaluationMagnitude n (a*a) b) (choose lower upper) := by
    apply choose_bounded (evaluationMagnitude_pos (Nat.mul_pos positive positive) pointPos)
    · intro q member
      obtain ⟨row,initial,rfl⟩ := List.mem_map.mp member
      exact eval_bounded (endpoint_bounded (inside row (mem_lowerRows.mp initial).1)) pointPos point
    · intro q member
      obtain ⟨row,initial,rfl⟩ := List.mem_map.mp member
      exact eval_bounded (endpoint_bounded (inside row (mem_upperRows.mp initial).1)) pointPos point
  intro i
  induction i using Fin.cases with
  | zero => exact head
  | succ i =>
    exact (point i).mono (evaluationMagnitude_ge (Nat.mul_pos positive positive) pointPos)

/-- Bound the absolute numerators and denominators of the returned exact
point, starting from a uniform bound on the input row magnitudes. -/
def solutionMagnitude : Nat → Nat → Nat
  | 0,_ => 1
  | n+1,a => evaluationMagnitude n (a*a) (solutionMagnitude n (projectionMagnitude a))

private theorem solutionMagnitude_pos (n : Nat) {a : Nat} (positive : 0 < a) :
    0 < solutionMagnitude n a := by
  induction n generalizing a with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    exact evaluationMagnitude_pos (Nat.mul_pos positive positive)
      (ih (positive.trans_le (projectionMagnitude_ge positive)))

private theorem solveStored_bounded (n : Nat) {a : Nat} (positive : 0 < a) (rows : List (Row n))
    (inside : ∀ r ∈ rows, r.Bounded a) {x : Vector ℚ n} (found : (solveCountedStored n rows).1 = some x) :
    ∀ i, Bounded (solutionMagnitude n a) (x.get i) := by
  induction n generalizing a with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    change (match (solveCountedStored n (project rows).rows).1 with
      | none => (none, _)
      | some y => (some (restore (project rows) y), _)).1 = some x at found
    cases child : (solveCountedStored n (project rows).rows).1 with
    | none => rw [child] at found; contradiction
    | some y =>
      simp only [child,Option.some.injEq] at found
      subst x
      have projectedPositive := positive.trans_le (projectionMagnitude_ge positive)
      exact restored_bounded positive (solutionMagnitude_pos n projectedPositive) rows inside y
        (ih projectedPositive (project rows).rows (projected_bounded positive rows inside) child)

theorem solveCounted_bounded (n : Nat) {a : Nat} (positive : 0 < a) (rows : List (Row n))
    (inside : ∀ r ∈ rows, r.Bounded a) {point : Fin n → ℚ} (found : (solveCounted n rows).1 = some point) :
    ∀ i, Bounded (solutionMagnitude n a) (point i) := by
  obtain ⟨x,h,rfl⟩ := Option.map_eq_some_iff.mp found
  exact solveStored_bounded n positive rows inside h

end DirectedFlowCutGap.RationalFourierMotzkin
