import Additive

/-! The two directions of the spanner inequality, page 15 footnote 2,
and the exact equal-radius argument on pages 20–22. -/
namespace Details
open SimpleGraph Finset AdditiveLB

theorem printed {V : Type} {G H : SimpleGraph V} (sub : H ≤ G) (k : ℕ) (x y : V) :
    G.edist x y ≤ H.edist x y + ↑k :=
  (edist_anti sub).trans le_self_add

theorem no_constant (ε : ℝ) (small : ε < 1/3)
    (C : ℝ) (hc : 0 ≤ C) (k N : ℕ) :
    ∃ n ≥ N, ∃ G : SimpleGraph (Fin n), ∀ H ≤ G,
      (Nat.card H.edgeSet : ℝ) ≤ C*(n:ℝ)^(1+ε) →
      ∃ x y, G.edist x y + ↑k < H.edist x y := by
  obtain ⟨δ,hd,h⟩ := four_thirds (1/3-ε) (by linarith)
  obtain ⟨n,hn,⟨G,bad⟩,_⟩ := labelled h C k hc (Nat.cast_nonneg _) (N+1)
  rw [show (4:ℝ)/3-(1/3-ε) = 1+ε by ring] at bad
  refine ⟨n,by omega,G,fun H sub cap ↦ ?_⟩
  obtain ⟨x,y,d,g,dist,lo,big⟩ := bad H sub cap
  have q := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega) : (1:ℝ) ≤ n) hd.le
  have lt : k < g := by exact_mod_cast (show (k:ℝ) < g by nlinarith [(Nat.cast_nonneg (α := ℝ) k)])
  refine ⟨x,y,?_⟩
  rw [dist,← Nat.cast_add]
  exact lt_of_lt_of_le (ENat.natCast_lt_natCast.mpr (by omega)) lo

/-! Conditional comparison of exponents. Write q for the exponent of the
number of base pairs, s for that of their distance. The dimensional density
input is external. Only its d=3 case is stated numerically in v2. -/
def feasible (d : ℕ) (q s : ℝ) :=
  0 ≤ s ∧ ((d:ℝ)+1)*q + ((d:ℝ)^2+1)*s ≤ 2*d ∧ 1+q+2*s ≤ 2*q

theorem optimum (d : ℕ) (hd : 2 ≤ d) (q s : ℝ) (h : feasible d q s) :
    22*s ≤ 1+q+2*s ∧ (22*s = 1+q+2*s → (d = 3 ∨ d = 4) ∧ q = 11/9 ∧ s = 1/9) := by
  obtain ⟨pos,cap,space⟩ := h
  have lead : (1+2*s)*((d:ℝ)+1) ≤ q*(d+1) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have rate : ((d:ℝ)^2 + 2*d + 3)*s ≤ d-1 := by linarith
  have gap : 0 ≤ ((d:ℝ)-3)*(d-4) := by
    rcases le_or_gt d 3 with le|gt
    · have l : (d:ℝ) ≤ 3 := by exact_mod_cast le
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have r : 4 ≤ (d:ℝ) := by exact_mod_cast gt
      exact mul_nonneg (by linarith) (by linarith)
  have p : 0 < (d:ℝ)-1 := by
    have h2 : (2:ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have b : 9*s ≤ 1 := by
    apply le_of_mul_le_mul_right _ p
    linarith [mul_nonneg gap pos]
  refine ⟨by linarith,fun eq ↦ ?_⟩
  have a : s = 1/9 := by linarith
  rw [a] at rate
  have z : ((d:ℝ)-3)*(d-4) = 0 := by linarith
  refine ⟨?_,by linarith,a⟩
  rcases mul_eq_zero.mp z with t|t
  · left; exact_mod_cast (sub_eq_zero.mp t)
  · right; exact_mod_cast (sub_eq_zero.mp t)

/-- Boundary equality, and arbitrary approach with strict space slack. -/
theorem attains (d : ℕ) (hd : d = 3 ∨ d = 4) (ε : ℝ) (he : 0 < ε) :
    feasible d (11/9) (1/9) ∧
      ∃ q s : ℝ, feasible d q s ∧ 0 < s ∧ 1+q+2*s < 2*q ∧
        (1/22-ε)*(1+q+2*s) < s ∧ ((d:ℝ)+1)*q + ((d:ℝ)^2+1)*s = 2*d := by
  let u := min (1/18:ℝ) ε
  have hu : 0 < u := lt_min (by norm_num) he
  have us : u ≤ 1/18 := min_le_left _ _
  have ue : u ≤ ε := min_le_right _ _
  rcases hd with rfl|rfl
  · refine ⟨by norm_num [feasible],11/9+5*u/2,1/9-u,?_,?_,?_,?_,?_⟩ <;>
      norm_num [feasible] <;> (repeat' constructor) <;> nlinarith [mul_pos he hu]
  · refine ⟨by norm_num [feasible],11/9+17*u/5,1/9-u,?_,?_,?_,?_,?_⟩ <;>
      norm_num [feasible] <;> (repeat' constructor) <;> nlinarith [mul_pos he hu]

variable {d k : ℕ}
def square (x : Fin d → ℝ) := ∑ a, x a ^ 2

theorem strict (v : Fin k → Fin d → ℝ) (r : ℝ) (same : ∀ i, square (v i) = r)
    (different : ∃ i j, v i ≠ v j) :
    square (fun a ↦ ∑ i, v i a) < (k:ℝ)^2*r := by
  have pair (i j : Fin k) : (∑ a, v i a * v j a) ≤ r := by
    have g := sum_le_sum (s := univ) (fun a _ ↦
      (show 2*(v i a * v j a) ≤ (v i a)^2 + (v j a)^2 by nlinarith [sq_nonneg (v i a-v j a)]))
    rw [← mul_sum,sum_add_distrib] at g
    unfold square at same
    linarith [same i,same j]
  obtain ⟨i,j,ne⟩ := different
  have lt : (∑ a, v i a * v j a) < r := by
    obtain ⟨a,ha⟩ := Function.ne_iff.mp ne
    have g := sum_lt_sum (s := univ) (fun b _ ↦
      (show 2*(v i b * v j b) ≤ (v i b)^2 + (v j b)^2 by nlinarith [sq_nonneg (v i b-v j b)]))
      ⟨a,mem_univ _,by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr ha)]⟩
    rw [← mul_sum,sum_add_distrib] at g
    unfold square at same
    linarith [same i,same j]
  have g := sum_lt_sum (s := univ) (fun u _ ↦ sum_le_sum (s := univ) (fun w _ ↦ pair u w))
    ⟨i,mem_univ _,sum_lt_sum (fun w _ ↦ pair i w) ⟨j,mem_univ _,lt⟩⟩
  have h (u : Fin k) : (∑ w, ∑ a, v u a*v w a) = ∑ a, v u a*(∑ w, v w a) := by
    rw [sum_comm]; simp only [mul_sum]
  simp_rw [h] at g
  rw [sum_comm] at g
  simp only [← sum_mul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at g
  unfold square
  simp only [sq]
  linarith

/-- The average can be on the same sphere only for the constant tuple. -/
theorem sphere (hk : 0 < k) (v : Fin k → Fin d → ℝ) (x : Fin d → ℝ)
    (same : ∀ i, square (v i) = square x)
    (avg : ∀ a, (∑ i, v i a) = (k:ℝ)*x a) : ∀ i, v i = x := by
  have flat : ∀ i j, v i = v j := by
    by_contra! h
    have t := strict v _ same h
    have eq : square (fun a ↦ ∑ i, v i a) = (k:ℝ)^2 * square x := by
      simp only [square,avg,mul_pow,mul_sum]
    exact t.ne eq
  intro i
  funext a
  have eq : (∑ j, v j a) = ∑ _ : Fin k, v i a := sum_congr rfl fun j _ ↦ congrFun (flat j i) a
  rw [avg] at eq
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at eq
  exact mul_left_cancel₀ (by positivity : (k:ℝ) ≠ 0) eq.symm

/-- In the wrong strictness condition the comparison vector alone can differ. -/
theorem strict_counterexample :
    let a : Fin 2 → ℕ := fun i ↦ i.val+1
    let b : Fin 2 → ℕ := fun i ↦ 2-i.val
    a ≠ b ∧ (∑ i, a i ^ 2) = ∑ i, b i ^ 2 ∧
    (∑ i, (a i+a i)^2) = 2^2 * ∑ i, b i ^ 2 := by
  dsimp only
  refine ⟨fun h ↦ ?_,by decide,by decide⟩
  exact absurd (congrFun h 0) (by decide)

open Box
variable {p : ℕ}
def coord (x : Dir d p) (j : Fin d) := (x j).val + 1
def rad (x : Dir d p) := ∑ j, coord x j ^ 2

theorem bounds (hd : 0 < d) (x : Dir d p) : 0 < rad x ∧ rad x ≤ d*p^2 := by
  have : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  refine ⟨sum_pos (fun i _ ↦ by unfold coord; positivity) univ_nonempty,?_⟩
  calc
    _ ≤ ∑ _ : Fin d, p^2 := sum_le_sum fun i _ ↦ Nat.pow_le_pow_left (x i).isLt _
    _ = _ := by simp

/-- Exactly d p² possible nonzero squared radii. -/
theorem pigeonhole (hd : 0 < d) (hp : 0 < p) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ d*p^2 ∧
      p^d ≤ d*p^2 * Fintype.card {x : Dir d p // rad x = r} := by
  let f : Dir d p → Fin (d*p^2) :=
    fun x ↦ ⟨rad x-1,by obtain ⟨u,w⟩ := bounds hd x; omega⟩
  let g (i : Fin (d*p^2)) := Fintype.card {x // f x = i}
  have : Nonempty (Fin (d*p^2)) := ⟨⟨0,by positivity⟩⟩
  obtain ⟨i,_,hi⟩ := exists_max_image univ g univ_nonempty
  have t := sum_le_card_nsmul univ g (g i) hi
  have eq : ∑ j, g j = p^d := by
    unfold g
    rw [← Fintype.card_sigma,Fintype.card_congr (Equiv.sigmaFiberEquiv f)]
    simp [Dir]
  rw [eq,card_univ,Fintype.card_fin,smul_eq_mul] at t
  refine ⟨i.val+1,by omega,i.isLt,t.trans (Nat.mul_le_mul_left _ ?_)⟩
  let u : {x // f x = i} → {x : Dir d p // rad x = i.val+1} :=
    fun x ↦ ⟨x.val,by
      have h := congrArg Fin.val x.property
      change rad x.val-1 = i.val at h
      have := (bounds hd x.val).1
      omega⟩
  apply Fintype.card_le_of_injective u
  intro x y hx
  have w := congrArg Subtype.val hx
  exact Subtype.ext w

def code (k : ℕ) (x : Dir d p) := digits ((k+1)*p) (coord x) 0

theorem range_code (hd : 0 < d) (hk : 0 < k) (x : Dir d p) :
    1 ≤ code k x ∧ code k x ≤ ((k+1)*p)^d := by
  let b := (k+1)*p
  have hp : 0 < p := Nat.zero_lt_of_lt (x ⟨0,hd⟩).isLt
  have big : p < b := by unfold b; rw [Nat.succ_mul]; have := Nat.mul_pos hk hp; omega
  have bound (n : ℕ) (v : Fin n → ℕ) (lo : ∀ j, v j ≤ p) : digits b v 0 < b^n := by
    induction n with
    | zero => simp [digits]
    | succ n ih =>
      have u := Nat.mul_le_mul_left b (ih (fun i ↦ v i.succ) (fun i ↦ lo _))
      rw [Nat.mul_succ] at u
      rw [digits,pow_succ']
      have := lo 0
      omega
  refine ⟨?_,(bound d (coord x) (fun j ↦ (x j).isLt)).le⟩
  cases d with
  | zero => omega
  | succ d => unfold code; rw [digits]; unfold coord; omega

theorem integer_average (hk : 0 < k) (hp : 0 < p) (v : Fin k → Dir d p) (x : Dir d p)
    (h : ∀ i, rad (v i) = rad x) (avg : (∑ i, code k (v i)) = k*code k x) :
    ∀ i, v i = x := by
  have nc (w : Fin k → Dir d p) (j : Fin d) : (∑ i, coord (w i) j) < (k+1)*p := by
    have t := sum_le_sum (s := univ) (fun i _ ↦ (show coord (w i) j ≤ p from (w i j).isLt))
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at t
    rw [Nat.succ_mul]
    omega
  have eq : (∑ i, code k (v i)) = ∑ _ : Fin k, code k x := by simpa using avg
  unfold code at eq
  rw [digits_sum,digits_sum] at eq
  have e := (decode (by positivity) _ _ _ _ (nc v) (nc (fun _ ↦ x)) eq).1
  have s := sphere hk (fun i a ↦ (coord (v i) a : ℝ)) (fun a ↦ (coord x a : ℝ))
    (fun i ↦ by simp only [square]; have a := h i; unfold rad at a; exact_mod_cast a)
    (fun a ↦ by
      have q := congrFun e a
      simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at q
      exact_mod_cast q)
  intro i
  funext a
  have y : coord (v i) a = coord x a := by exact_mod_cast congrFun (s i) a
  exact Fin.ext (Nat.succ.inj y)

theorem code_unique (hk : 0 < k) (hp : 0 < p) (r : ℕ) :
    Function.Injective (fun x : {z : Dir d p // rad z = r} ↦ code k x.val) := by
  intro x y eq
  apply Subtype.ext
  exact integer_average hk hp (fun _ ↦ x.val) y.val (fun _ ↦ x.property.trans y.property.symm)
    (by simp [eq]) ⟨0,hk⟩

/-- The printed sphere construction along the subsequence p=t^(2d-1).
The floor in k is then exact. In particular d may be ceil(3/ε) for ε ≤ 1. -/
theorem original_digits (ε : ℝ) (hd : 3 ≤ d) (de : 3 ≤ (d:ℝ)*ε) (N₀ : ℕ) :
    ∃ N ≥ N₀, ∃ k : ℕ, 0 < k ∧ (N:ℝ)^((↑(2*d^2 : ℕ):ℝ)⁻¹) = k+1 ∧
      ∃ f : Fin ⌈(N:ℝ)^(1-ε)⌉₊ ↪ ℕ, (∀ i, 0 < f i ∧ f i ≤ N) ∧
      ∀ a (v : Fin k → Fin ⌈(N:ℝ)^(1-ε)⌉₊), (∑ i, f (v i)) = k*f a → ∀ i, v i = a := by
  have hd' : 0 < d := by omega
  let w := 2*d^2
  let z := (2*d-1)*(d-2)
  have hw : 0 < w := by unfold w; positivity
  have hz : 0 < z := Nat.mul_pos (by omega) (by omega)
  have gap : (w:ℝ)*(1-ε) < z := by
    unfold w z
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left de (Nat.cast_nonneg (α := ℝ) d)]
  obtain ⟨i,hi⟩ := threshold d (1-ε) w z (Nat.cast_nonneg _) hz gap
  let t := i+N₀+2
  let p := t^(2*d-1)
  let k := t-1
  let N := t^w
  have ht : 0 < t := by unfold t; omega
  have hk : 0 < k := by unfold k t; omega
  have hp : 0 < p := by unfold p; positivity
  have hn : t ≤ N := Nat.le_self_pow hw.ne' _
  have e : ((k+1)*p)^d = N := by
    rw [show k+1=t by unfold k; omega]
    unfold p N
    rw [← pow_succ',Nat.sub_add_cancel (by omega),← pow_mul]
    congr 1
    unfold w
    ring
  obtain ⟨r,_,_,mass⟩ := pigeonhole hd' hp
  let A := {x : Dir d p // rad x = r}
  have c : t^z ≤ d * Fintype.card A := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < p^2 by positivity)
    calc
      _ = p^d := by
        unfold z
        rw [pow_mul,show t^(2*d-1) = p from rfl,← pow_add,Nat.sub_add_cancel (by omega)]
      _ ≤ _ := mass.trans_eq (by unfold A; ring)
  have cap := hi t N (by unfold t; omega) (by omega) le_rfl
  have ca : ⌈(N:ℝ)^(1-ε)⌉₊ ≤ Fintype.card A := by
    apply Nat.ceil_le.mpr
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < d by positivity)
    exact cap.le.trans (by exact_mod_cast c)
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin ⌈(N:ℝ)^(1-ε)⌉₊) ≤ Fintype.card A by simpa using ca)
  let f := g.trans ⟨_,code_unique hk hp r⟩
  refine ⟨N,le_trans (by unfold t; omega : N₀ ≤ t) hn,k,hk,?_,f,?_,?_⟩
  · change (↑(t^w):ℝ)^((w:ℝ)⁻¹) = k+1
    rw [Nat.cast_pow,← Real.rpow_natCast_mul (by positivity),mul_inv_cancel₀ (by positivity),Real.rpow_one]
    exact_mod_cast (show t = k+1 by unfold k; omega)
  · intro a
    obtain ⟨left,right⟩ := range_code hd' hk (g a).val
    exact ⟨left,right.trans_eq e⟩
  · intro a v eq j
    apply g.injective
    apply Subtype.ext
    exact integer_average hk hp (fun i ↦ (g (v i)).val) (g a).val
      (fun i ↦ (g (v i)).property.trans (g a).property.symm) eq j

end Details
