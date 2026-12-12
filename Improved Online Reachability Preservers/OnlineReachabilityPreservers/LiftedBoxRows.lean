import OnlineReachabilityPreservers.BehrendSlopeRows

/-! Keep all points of a digit box by encoding a quadratic coordinate
above the digits. This gives regular rows without a bridge of any size. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset
local notation "Before" => SourceAudit.BeforeIn

variable {h : ℕ}

private def height (a : ℕ) (x : Fin h → ℕ) := ∑ j, x j * (a - x j)

private theorem height_bound {a : ℕ} {x : Fin h → ℕ} (fit : ∀ j, x j ≤ a) :
    height a x ≤ h*a^2/4 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
  unfold height
  rw [sum_mul]
  calc
    _ ≤ ∑ _j : Fin h, a^2 := by
      refine sum_le_sum fun j _ => ?_
      have eq := Nat.sub_add_cancel (fit j)
      have eqZ : ((a-x j : ℕ) : ℤ) + x j = a := by exact_mod_cast eq
      have inZ : (x j : ℤ) * ((a-x j : ℕ) : ℤ) * 4 ≤ (a:ℤ)^2 := by
        rw [show ((a-x j : ℕ) : ℤ) = a - (x j:ℤ) by linarith]
        nlinarith [sq_nonneg ((a:ℤ)-2*x j)]
      exact_mod_cast inZ
    _ = _ := by simp

private theorem height_eq {a : ℕ} {x : Fin h → ℕ} (fit : ∀ j, x j ≤ a) :
    height a x + (∑ j, (x j)^2) = a * ∑ j, x j := by
  unfold height
  rw [← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [sq,← mul_add,Nat.sub_add_cancel (fit j),mul_comm]

private theorem unpack {a b c d Q : ℕ} (lo : a < Q) (hi : b < Q)
    (eq : a + Q*c = b + Q*d) : a = b ∧ c = d := by
  have same := congrArg (fun x => x % Q) eq
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lo,Nat.mod_eq_of_lt hi] at same
  subst b
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (by omega : 0 < Q) (Nat.add_left_cancel eq)⟩

private theorem lift_separates {w d a : ℕ} (point : Fin d → Fin h → ℕ)
    (inj : Function.Injective point) (fit : ∀ i j, point i j ≤ a) :
    let b := w*a+1
    BoundedMeanSeparatingSlopes w
      (fun i => Behrend.map b (point i) + b^h * height a (point i)) := by
  intro b arity weight arcs river wt mean i pos
  let left := ∑ k, weight k • point (arcs k)
  let right := (∑ k, weight k) • point river
  have ld (j : Fin h) : left j < b := by
    simp only [left,Finset.sum_apply,Pi.smul_apply]
    change (∑ k, weight k*point (arcs k) j) < b
    refine Nat.lt_succ_of_le (le_trans (b := ∑ k, weight k * a) ?_ ?_)
    · exact sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (fit _ j)
    rw [← sum_mul]
    exact Nat.mul_le_mul_right _ wt
  have rd (j : Fin h) : right j < b := Nat.lt_succ_of_le (Nat.mul_le_mul wt (fit _ j))
  have eq : Behrend.map b left + b^h*(∑ k, weight k*height a (point (arcs k))) =
      Behrend.map b right + b^h*((∑ k, weight k)*height a (point river)) := by
    simp only [left,right,map_sum,map_nsmul]
    simp only [mul_add,sum_add_distrib,mul_left_comm _ (b^h),← mul_sum (a := b^h)] at mean
    exact mean
  obtain ⟨lower,upper⟩ := unpack (digit_map_lt_pow ld) (digit_map_lt_pow rd) eq
  have coords (j : Fin h) : (∑ k, weight k * point (arcs k) j) =
      (∑ k, weight k)*point river j := by
    have same := congrFun (Behrend.map_injOn ld rd lower) j
    simp only [left,right,Finset.sum_apply,Pi.smul_apply] at same
    exact same
  apply inj
  apply weighted_norm_mean_point_eq weight (fun k => point (arcs k)) (point river) coords _ i pos
  apply Nat.add_left_cancel (n := ∑ k, weight k * height a (point (arcs k)))
  conv_rhs => lhs; rw [upper]
  rw [← sum_add_distrib,← mul_add,height_eq (fit river)]
  simp_rw [← mul_add,height_eq (fit _)]
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by
    simp_rw [mul_left_comm _ a]
    rw [← mul_sum,coords]

/-- Radix for each digit multiplied by room for one quadratic coordinate.
The parameter a is the largest allowed digit, inclusive. -/
def liftedBoxModulus (w h a : ℕ) :=
  ((w-1)*a+1)^h * ((w-1)*(h*a^2/4)+1)

/-- Slopes and their common bound before the choice of incidence orientation. -/
theorem lifted_box_slope_data {w d h a q : ℕ}
    (long : 2 ≤ w) (enough : d ≤ (a+1)^h)
    (roomQ : liftedBoxModulus w h a ≤ q) :
    ∃ (slope : Fin d → ℕ) (bound : ℕ), Function.Injective slope ∧
      (∀ i, slope i ≤ bound) ∧ (w-1)*bound < q ∧ BoundedMeanSeparatingSlopes (w-1) slope := by
  classical
  let X := Fin h → Fin (a+1)
  have room : d ≤ Fintype.card X := by simpa [X,Fintype.card_fun] using enough
  let select : Fin d ↪ X := (Fin.castLEEmb room).trans (Fintype.equivFin X).symm.toEmbedding
  let point (i : Fin d) (j : Fin h) := (select i j).val
  have fit (i j) : point i j ≤ a := Nat.le_of_lt_succ (select i j).isLt
  have inj : Function.Injective point :=
    fun _ _ same => select.injective (funext fun j => Fin.ext (congrFun same j))
  let b := (w-1)*a+1
  let L := Behrend.map b (fun _ : Fin h => a)
  let slope (i) := Behrend.map b (point i) + b^h * height a (point i)
  have big : a < b :=
    (Nat.le_mul_of_pos_left _ (by omega : 0 < w-1)).trans_lt (Nat.lt_succ_self _)
  have small (i) : ∀ j, point i j < b := fun j => (fit i j).trans_lt big
  have separate : Function.Injective slope := by
    intro i j same
    exact inj (Behrend.map_injOn (small i) (small j)
      (unpack (digit_map_lt_pow (small i)) (digit_map_lt_pow (small j)) same).1)
  have low : (w-1)*L < b^h := by
    have eq : Behrend.map b ((w-1) • (fun _ : Fin h => a)) = (w-1)*L := by
      rw [map_nsmul,nsmul_eq_mul]; rfl
    rw [← eq]
    exact digit_map_lt_pow fun j => Nat.lt_succ_self _
  have limit : (w-1)*(L + b^h*(h*a^2/4)) < liftedBoxModulus w h a := by
    change _ < b^h * ((w-1)*(h*a^2/4)+1)
    rw [mul_add, mul_left_comm (w-1) (b^h),mul_add (b^h),mul_one,add_comm]
    exact Nat.add_lt_add_left low _
  exact ⟨slope,_,separate,fun i => Nat.add_le_add (Behrend.map_monotone b (fit i))
    (Nat.mul_le_mul_left _ (height_bound (fit i))),limit.trans_le roomQ,lift_separates point inj fit⟩

/-- Any larger modulus also prevents carries and wraparound. -/
theorem lifted_box_rows_at_modulus {w d h a q : ℕ}
    (long : 2 ≤ w) (enough : d ≤ (a+1)^h)
    (roomQ : liftedBoxModulus w h a ≤ q) :
    ∃ rows : Fin (d*q) → List (Fin (w*q)), Function.Injective rows ∧
      (∀ i, rows i ≠ [] ∧ (rows i).Nodup ∧ (rows i).length = w) ∧
      (∀ k, IsEmpty (Bridge (Before rows) k)) ∧
      (∑ i, (rows i).length) = w*(d*q) ∧
      (∀ v, (occurrences (fun i => (rows i).toFinset) v).card = d) ∧ listOutputAverageCaps rows := by
  obtain ⟨s,_,inj,fit,room,sep⟩ := lifted_box_slope_data long enough roomQ
  exact bounded_mean_slope_rows_all_free _ long s inj fit room sep

/-- Every point of the box is available as a distinct slope.
The last coordinate determines the second moment of the other digits. -/
theorem lifted_box_rows_all_free {w d h a : ℕ}
    (long : 2 ≤ w) (enough : d ≤ (a+1)^h) :
    let q := liftedBoxModulus w h a
    ∃ rows : Fin (d*q) → List (Fin (w*q)), Function.Injective rows ∧
      (∀ i, rows i ≠ [] ∧ (rows i).Nodup ∧ (rows i).length = w) ∧
      (∀ k, IsEmpty (Bridge (Before rows) k)) ∧
      (∑ i, (rows i).length) = w*(d*q) ∧
      (∀ v, (occurrences (fun i => (rows i).toFinset) v).card = d) ∧ listOutputAverageCaps rows := by
  exact lifted_box_rows_at_modulus long enough le_rfl

/-- Disjoint copies of the block meet the four original thresholds
and keep at least one eighth of the reference mass. -/
theorem exists_frozen_full_all_of_lifted_box_room {n p M h a : ℕ}
    (hn : 0 < n) (hp : 0 < p) (denseV : 8*n ≤ M) (denseP : 8*p ≤ M)
    (enough : frozenLowerWidth M n ≤ (a+1)^h)
    (room : let degree := frozenLowerWidth M n
            let width := frozenLowerWidth M p
            let modulus := liftedBoxModulus width h a
            width*modulus ≤ n ∧ degree*modulus ≤ p) :
    ∃ v ≤ n, ∃ t ≤ p, ∃ clean : Fin t → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      (∀ d, IsEmpty (Bridge (Before clean) d)) ∧
      M ≤ 8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  let degree := frozenLowerWidth M n
  let width := frozenLowerWidth M p
  let modulus := liftedBoxModulus width h a
  obtain ⟨degreeTwo,lowerV,upperV⟩ := frozenLowerWidth_bounds hn denseV
  obtain ⟨widthTwo,lowerI,upperI⟩ := frozenLowerWidth_bounds hp denseP
  have degreePos : 0 < degree := zero_lt_two.trans_le degreeTwo
  have widthPos : 0 < width := zero_lt_two.trans_le widthTwo
  have modulusPos : 0 < modulus := by dsimp [modulus,liftedBoxModulus]; positivity
  obtain ⟨rows,distinct,valid,allFree,_,degreeExact,_⟩ := lifted_box_rows_all_free widthTwo enough
  have massFit : width*(degree*modulus) ≤ M := (Nat.mul_le_mul_left width room.2).trans upperI
  have free : BridgeFree (Before rows) (min n p) := fun d _ => allFree d
  obtain ⟨v,vFit,t,tFit,clean,cleanDistinct,cleanValid,cleanFree,retained,upper,caps⟩ :=
    frozen_of_compatible_regular_path_block rows distinct
      (fun i => ⟨(valid i).1,(valid i).2.1⟩) free (fun i => (valid i).2.2) degreeExact
      (by positivity) (by positivity) widthPos room.1 room.2 massFit lowerV lowerI
      (upperV.trans (by omega)) (upperI.trans (by omega))
  exact ⟨v,vFit,t,tFit,clean,cleanDistinct,cleanValid,
    bridgeFree_all_of_cutoff_ge_min cleanFree (min_le_min vFit tFit),retained,upper,caps⟩

/-- One digit for w ≥ d, two digits for w ≤ d. The two-coordinate
choice trades a power of the degree for a power of the length. -/
theorem lifted_box_two_sizes {w d : ℕ} (wide : 2 ≤ w) (degree : 2 ≤ d) :
    (d ≤ (d-1+1)^1 ∧ 2*liftedBoxModulus w 1 (d-1) ≤ w^2*d^3) ∧
    (d ≤ (Nat.sqrt (d-1)+1)^2 ∧ 2*liftedBoxModulus w 2 (Nat.sqrt (d-1)) ≤ w^3*d^2) := by
  have base {a : ℕ} (ha : 0 < a) : (w-1)*a+1 ≤ w*a := by
    have h := congrArg (fun k : ℕ => k*a) (Nat.sub_add_cancel (by omega : 1 ≤ w))
    simp only [add_mul,one_mul] at h
    omega
  have top {N b : ℕ} (big : 2 ≤ N) (fit : b ≤ 2*N) :
      2*((w-1)*(b/4)+1) ≤ w*N := by
    have eq := Nat.sub_add_cancel (by omega : 1 ≤ w)
    calc
      _ = (w-1)*(2*(b/4))+2 := by ring
      _ ≤ (w-1)*N+N := Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) big
      _ = _ := by rw [← Nat.succ_mul,Nat.succ_eq_add_one,eq]
  let a := Nat.sqrt (d-1)
  have sa : a^2 ≤ d-1 := by rw [sq]; exact Nat.sqrt_le _
  have sb : d ≤ (a+1)^2 := by
    rw [sq]
    have := Nat.lt_succ_sqrt (d-1)
    change d-1 < (a+1)*(a+1) at this
    omega
  have pa : 0 < a := by
    by_contra! h
    rw [show a = 0 by omega] at sb
    norm_num at sb
    omega
  refine ⟨⟨by rw [pow_one]; omega,?_⟩,⟨sb,?_⟩⟩
  · have small := Nat.pow_le_pow_left (Nat.sub_le d 1) 2
    have h := top (N := d^2) (b := 1*(d-1)^2) (by nlinarith) (by omega)
    unfold liftedBoxModulus
    rw [pow_one,mul_left_comm 2]
    exact (Nat.mul_le_mul ((base (by omega : 0 < d-1)).trans (Nat.mul_le_mul_left w
      (Nat.sub_le d 1))) h).trans_eq (by ring)
  · have h := top (N := d) (b := 2*a^2) degree (by omega)
    unfold liftedBoxModulus
    rw [mul_left_comm 2]
    have low : ((w-1)*a+1)^2 ≤ w^2*d := (Nat.pow_le_pow_left (base pa) 2).trans
      (by rw [mul_pow]; exact Nat.mul_le_mul_left _ (by omega))
    exact (Nat.mul_le_mul low h).trans_eq (by ring)

private theorem box_room {n p M w d u v q : ℕ}
    (hn : 0 < n) (hp : 0 < p) (width : (8*p)*w ≤ 3*M) (degree : (8*n)*d ≤ 3*M)
    (sum : u+v=5) (size : 2*q ≤ w^u*d^v)
    (density : M^6 ≤ 512*(n^(v+1)*p^(u+1))) :
    w*q ≤ n ∧ d*q ≤ p := by
  have cap {a b : ℕ} (combined : a+b=6) :
      (w^a*d^b)*((8*p)^a*(8*n)^b) ≤ 2*8^6*(n^(v+1)*p^(u+1)) := by
    calc
      _ = ((8*p)*w)^a*((8*n)*d)^b := by simp only [mul_pow]; ring
      _ ≤ (3*M)^a*(3*M)^b :=
        Nat.mul_le_mul (Nat.pow_le_pow_left width _) (Nat.pow_le_pow_left degree _)
      _ = 3^6*M^6 := by rw [← pow_add,combined,mul_pow]
      _ ≤ 3^6*(512*(n^(v+1)*p^(u+1))) := Nat.mul_le_mul_left _ density
      _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by decide)
  constructor
  · apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2*((8*p)^(u+1)*(8*n)^v))
    calc
      _ = w*(2*q)*((8*p)^(u+1)*(8*n)^v) := by ring
      _ ≤ w^(u+1)*d^v*((8*p)^(u+1)*(8*n)^v) :=
        Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left w size).trans_eq (by rw [pow_succ]; ring))
      _ ≤ _ := cap (by omega)
      _ = _ := by
        rw [mul_pow,mul_pow,show 8^6 = 8^(u+1)*8^v by rw [← pow_add,show u+1+v=6 by omega]]
        ring
  · apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2*((8*p)^u*(8*n)^(v+1)))
    calc
      _ = d*(2*q)*((8*p)^u*(8*n)^(v+1)) := by ring
      _ ≤ w^u*d^(v+1)*((8*p)^u*(8*n)^(v+1)) :=
        Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left d size).trans_eq (by rw [pow_succ]; ring))
      _ ≤ _ := cap (by omega)
      _ = _ := by
        rw [mul_pow,mul_pow,show 8^6 = 8^u*8^(v+1) by rw [← pow_add,show u+(v+1)=6 by omega]]
        ring

/-- A symmetric original-average regime. No assumption on the
input's overlaps, arrival order, bridge cutoff or extremality is needed. -/
theorem exists_frozen_full_all_of_symmetric_density {n p M : ℕ}
    (hn : 0 < n) (hp : 0 < p) (denseV : 8*n ≤ M) (denseP : 8*p ≤ M)
    (density : M^6 ≤ 512*(n*p)^3*max n p) :
    ∃ v ≤ n, ∃ t ≤ p, ∃ clean : Fin t → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      (∀ k, IsEmpty (Bridge (Before clean) k)) ∧
      M ≤ 8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  have cap {b : ℕ} (dense : 8*b ≤ M) : (8*b)*frozenLowerWidth M b ≤ 3*M := by
    unfold frozenLowerWidth
    have floor := Nat.div_mul_le_self (M-1) (4*b)
    calc
      _ = 2*(((M-1)/(4*b))*(4*b))+8*b := by ring
      _ ≤ 3*M := by omega
  obtain ⟨⟨one,left⟩,⟨two,right⟩⟩ := lifted_box_two_sizes
    (frozenLowerWidth_bounds hp denseP).1 (frozenLowerWidth_bounds hn denseV).1
  rcases le_total p n with le | le
  · rw [max_eq_left le] at density
    exact exists_frozen_full_all_of_lifted_box_room hn hp denseV denseP one
      (box_room hn hp (cap denseP) (cap denseV) (by decide : 2+3=5) left
        (density.trans_eq (by ring)))
  · rw [max_eq_right le] at density
    exact exists_frozen_full_all_of_lifted_box_room hn hp denseV denseP two
      (box_room hn hp (cap denseP) (cap denseV) (by decide : 3+2=5) right
        (density.trans_eq (by ring)))

/-- At every cutoff from two on, the symmetric density condition gives
a literal all-cutoff witness even below the dense range. -/
theorem regularization_literal_half_full_all_of_symmetric_density {n p k : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i ≠ [] ∧ (paths i).Nodup) (half : HalfBridgeFree (Before paths) k)
    (two : 2 ≤ k) (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length)
    (density : (∑ i, (paths i).length)^6 ≤ 512*(n*p)^3*max n p) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ rows : Fin q → List (Fin v), Function.Injective rows ∧
      (∀ i, rows i ≠ [] ∧ (rows i).Nodup) ∧ (∀ cutoff, BridgeFree (Before rows) cutoff) ∧
      M ≤ 8*(∑ i, (rows i).length) ∧ (∑ i, (rows i).length) ≤ M ∧ frozenListCaps n p M rows := by
  by_cases low : (∑ i, (paths i).length) ≤ 8*max n p
  · exact regularization_literal_half_full_all_of_low_mass paths distinct valid half two hn hp dense low
  obtain ⟨v,hv,q,hq,rows,inj,nd,ok,mass,upper,caps⟩ :=
    exists_frozen_full_all_of_symmetric_density hn hp (by omega) (by omega) density
  exact ⟨v,hv,q,hq,rows,inj,nd,fun _ j _ => ok j,mass,upper,caps⟩

/-- Indexed version with simultaneous full exclusion. -/
theorem regularization_list_half_full_all_of_symmetric_density {n p k : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (half : HalfBridgeFree (Before paths) k) (two : 2 ≤ k) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (density : (∑ i, (paths i).length)^6 ≤ 512*(n*p)^3*max n p) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ rows : Fin q → List (Fin v),
      (∀ i, (rows i).Nodup) ∧ (∀ cutoff, BridgeFree (Before rows) cutoff) ∧
      M ≤ 8*(∑ i, (rows i).length) ∧ (∑ i, (rows i).length) ≤ M ∧ frozenListCaps n p M rows := by
  by_cases low : (∑ i, (paths i).length) ≤ 8*max n p
  · obtain ⟨v,hv,q,hq,rows,nd,ok,mass,upper,caps⟩ :=
      regularization_list_frozen_low_mass_at_cutoff (min n p) paths simple half two hn hp dense long low
    exact ⟨v,hv,q,hq,rows,nd,fun _ j _ => bridgeFree_all_of_cutoff_ge_min ok (min_le_min hv hq) j,
      mass,upper,caps⟩
  obtain ⟨v,hv,q,hq,rows,_,nd,ok,mass,upper,caps⟩ :=
    exists_frozen_full_all_of_symmetric_density hn hp (by omega) (by omega) density
  exact ⟨v,hv,q,hq,rows,fun i => (nd i).2,fun _ j _ => ok j,mass,upper,caps⟩

/-- The symmetric test strictly extends the earlier packed density test
on actual systems of unbounded length and degree. This concerns the
two numerical sufficient conditions, not necessity of either test. -/
theorem lifted_box_strict_density_examples (w : ℕ) (large : 64 < w) :
    ∃ n p : ℕ, 0 < n ∧ p = w*n ∧
      ∃ rows : Fin p → List (Fin n), Function.Injective rows ∧
        (∀ i, rows i ≠ [] ∧ (rows i).Nodup ∧ (rows i).length = w) ∧
        (∀ v, (occurrences (fun i => (rows i).toFinset) v).card = w^2) ∧
        (∀ k, IsEmpty (Bridge (Before rows) k)) ∧
        let M := ∑ i, (rows i).length
        128*n^4*p^3 < M^6 ∧ M^6 ≤ 512*(n*p)^3*max n p := by
  let a := w-1
  let q := liftedBoxModulus w 2 a
  have eq : a+1 = w := by unfold a; omega
  have pos : 0 < w := by omega
  have qp : 0 < q := by unfold q liftedBoxModulus; positivity
  have root : Nat.sqrt (w^2-1) = a := by
    have le : a^2 ≤ w^2-1 := by rw [← eq]; exact Nat.le_sub_one_of_lt (by nlinarith)
    have lt : w^2-1 < (a+1)^2 := by rw [eq]; exact Nat.sub_lt (by positivity) (by decide)
    rw [sq a] at le
    rw [sq (a+1)] at lt
    exact le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr lt)) (Nat.le_sqrt.mpr le)
  have high : 2*q ≤ w^7 := by
    have h := (lifted_box_two_sizes (w := w) (d := w^2) (by omega) (by nlinarith)).2.2
    rw [root] at h
    exact h.trans_eq (by ring)
  have low : w^7 ≤ 512*q := by
    have bound : w ≤ 2*a := by omega
    have hh : a^2 ≤ 2*(2*a^2/4)+1 := by omega
    have top : a^3 ≤ 4*(a*(2*a^2/4)+1) := by
      have ha : 2 ≤ a^2 := by nlinarith
      have h := Nat.mul_le_mul_left a (show a^2 ≤ 4*(2*a^2/4) by omega)
      nlinarith only [h]
    have base : a^2 ≤ a*a+1 := by rw [sq]; omega
    calc
      _ ≤ (2*a)^7 := Nat.pow_le_pow_left bound _
      _ = 128*((a^2)^2*a^3) := by ring
      _ ≤ 128*((a*a+1)^2*(4*(a*(2*a^2/4)+1))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left base _) top)
      _ = 512*q := by change _ = 512*((a*a+1)^2*(a*(2*a^2/4)+1)); ring
  obtain ⟨rows,inj,valid,ok,mass,deg,_⟩ :=
    lifted_box_rows_all_free (w := w) (d := w^2) (h := 2) (a := a) (by omega) (by rw [eq])
  refine ⟨w*q,w^2*q,by positivity,by ring,rows,inj,valid,deg,ok,?_⟩
  dsimp only
  rw [mass]
  change 128*(w*q)^4*(w^2*q)^3 < (w*(w^2*q))^6 ∧
    (w*(w^2*q))^6 ≤ 512*(w*q*(w^2*q))^3*max (w*q) (w^2*q)
  constructor
  · have h : 128*q < w^8 := by
      calc
        _ = 64*(2*q) := by ring
        _ ≤ 64*w^7 := Nat.mul_le_mul_left _ high
        _ < w*w^7 := Nat.mul_lt_mul_of_pos_right large (by positivity)
        _ = _ := by ring
    convert Nat.mul_lt_mul_of_pos_right h (by positivity : 0 < w^10*q^6) using 1 <;> ring
  · rw [max_eq_right (Nat.mul_le_mul_right q (show w ≤ w^2 by nlinarith))]
    convert Nat.mul_le_mul_right (w^11*q^6) low using 1 <;> ring

end OnlineReachabilityPreservers
