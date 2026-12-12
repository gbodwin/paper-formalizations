import OnlineReachabilityPreservers.LiftedBoxRows

/-! A polynomial sufficient condition in every positive digit dimension. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- Select the least alphabet size that admits all d slopes.
This loses no rounding factor in the power of d. -/
theorem lifted_box_choose_alphabet {w d h : ℕ} (wide : 2 ≤ w)
    (degree : 2 ≤ d) (pos : 0 < h) :
    ∃ a, d ≤ (a+1)^h ∧
      (liftedBoxModulus w h a)^h ≤ h^h*w^(h*(h+1))*d^(h+2) := by
  have possible : ∃ b : ℕ, d ≤ (b+1)^h :=
    ⟨d,(Nat.le_succ d).trans (Nat.le_self_pow (by omega) _)⟩
  let a := Nat.find possible
  have fit : d ≤ (a+1)^h := Nat.find_spec possible
  have ha : 0 < a := by
    by_contra! n
    rw [show a = 0 by omega,zero_add,one_pow] at fit
    omega
  have small : a^h ≤ d := by
    have := Nat.find_min possible (show a-1 < a by omega)
    rw [Nat.sub_add_cancel ha] at this
    exact le_of_not_ge this
  have radix (z : ℕ) (hz : 0 < z) : (w-1)*z+1 ≤ w*z := by
    have eq := Nat.sub_add_cancel (show 1 ≤ w by omega)
    calc
      _ ≤ (w-1)*z+z := by omega
      _ = _ := by rw [← Nat.succ_mul,Nat.succ_eq_add_one,eq]
  have cap : liftedBoxModulus w h a ≤ (w*a)^h * (w*(h*a^2)) := by
    apply Nat.mul_le_mul (Nat.pow_le_pow_left (radix a ha) _)
    exact (Nat.add_le_add_right (Nat.mul_le_mul_left (w-1) (Nat.div_le_self (h*a^2) 4)) 1).trans
      (radix _ (by positivity))
  refine ⟨a,fit,(Nat.pow_le_pow_left cap h).trans ?_⟩
  calc
    _ = h^h*w^(h*(h+1))*(a^h)^(h+2) := by
      simp only [mul_pow,← pow_mul]
      ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left small _)

theorem lifted_box_dimension_room {n p M w d h q u v : ℕ}
    (hn : 0 < n) (hp : 0 < p) (pos : 0 < h)
    (width : (8*p)*w ≤ 3*M) (degree : (8*n)*d ≤ 3*M)
    (size : q^h ≤ h^h*w^u*d^v)
    (density : h^h*(3*M)^(u+v+h) ≤ 8^(u+v+h)*n^(v+h)*p^(u+h)) :
    w*q ≤ n ∧ d*q ≤ p := by
  have cap (a b : ℕ) (sum : a+b=u+v+h) :
      h^h*w^a*d^b*((8*p)^a*(8*n)^b) ≤ 8^(u+v+h)*n^(v+h)*p^(u+h) := by
    refine le_trans ?_ density
    rw [← sum,pow_add (3*M)]
    calc
      _ = h^h*(((8*p)*w)^a*((8*n)*d)^b) := by simp only [mul_pow]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left width _)
        (Nat.pow_le_pow_left degree _))
  constructor
  · apply le_of_pow_le_pow_left₀ pos.ne' (Nat.zero_le _)
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (8*p)^(u+h)*(8*n)^v)
    rw [mul_pow w]
    calc
      _ ≤ h^h*w^(u+h)*d^v*((8*p)^(u+h)*(8*n)^v) :=
        Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left (w^h) size).trans_eq (by rw [pow_add w]; ring))
      _ ≤ _ := cap _ _ (by omega)
      _ = _ := by
        rw [mul_pow (8:ℕ) p,mul_pow (8:ℕ) n,pow_add n,
          show 8^(u+v+h) = 8^(u+h)*8^v by rw [← pow_add,show u+h+v=u+v+h by omega]]
        ring
  · apply le_of_pow_le_pow_left₀ pos.ne' (Nat.zero_le _)
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (8*p)^u*(8*n)^(v+h))
    rw [mul_pow d]
    calc
      _ ≤ h^h*w^u*d^(v+h)*((8*p)^u*(8*n)^(v+h)) :=
        Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left (d^h) size).trans_eq (by rw [pow_add d]; ring))
      _ ≤ _ := cap _ _ (by omega)
      _ = _ := by
        rw [mul_pow (8:ℕ) p,mul_pow (8:ℕ) n,pow_add p,
          show 8^(u+v+h) = 8^u*8^(v+h) by rw [← pow_add,add_assoc u v h]]
        ring

/-- For every h ≥ 1 the original caps hold up to a constant times
n^(2/(h+2)) p^(h/(h+1)). The inequality is written with natural powers. -/
theorem exists_frozen_full_all_of_lifted_box_power {n p M h : ℕ}
    (hn : 0 < n) (hp : 0 < p) (denseV : 8*n ≤ M) (denseP : 8*p ≤ M)
    (pos : 0 < h)
    (density : h^h*(3*M)^((h+1)*(h+2)) ≤ 8^((h+1)*(h+2))*n^(2*h+2)*p^(h*(h+2))) :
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
  obtain ⟨a,enough,limit⟩ := lifted_box_choose_alphabet
    (frozenLowerWidth_bounds hp denseP).1 (frozenLowerWidth_bounds hn denseV).1 pos
  apply exists_frozen_full_all_of_lifted_box_room hn hp denseV denseP enough
  apply lifted_box_dimension_room hn hp pos (cap denseP) (cap denseV) limit
  rw [show h*(h+1)+(h+2)+h=(h+1)*(h+2) by ring,
    show h+2+h=2*h+2 by omega,show h*(h+1)+h=h*(h+2) by ring]
  exact density

/-- Common size calculation for both orientations of the three-digit example. -/
theorem lifted_box_third_dimension_size (w : ℕ) (pos : 0 < w) :
    w^6 ≤ (w^2-1+1)^3 ∧ liftedBoxModulus w 3 (w^2-1) ≤ w^14 := by
  have sq : 0 < w^2 := by positivity
  let a := w^2-1
  have ha : a+1 = w^2 := Nat.sub_add_cancel sq
  have fits : w^6 ≤ (a+1)^3 := by rw [ha]; exact le_of_eq (by ring)
  have radix {x y : ℕ} (le : x ≤ y) (py : 0 < y) : (w-1)*x+1 ≤ w*y := by
    have eq := Nat.sub_add_cancel pos
    calc
      _ ≤ (w-1)*y+y := Nat.add_le_add (Nat.mul_le_mul_left _ le) py
      _ = _ := by rw [← Nat.succ_mul,Nat.succ_eq_add_one,eq]
  have size : liftedBoxModulus w 3 a ≤ w^14 := by
    have bound : a^2 ≤ w^4 := (Nat.pow_le_pow_left (by omega : a ≤ w^2) 2).trans_eq (by ring)
    have top : 3*a^2/4 ≤ w^4 := by omega
    exact (Nat.mul_le_mul (Nat.pow_le_pow_left (radix (by omega : a ≤ w^2) sq) 3)
      (radix top (by positivity))).trans_eq (by ring)
  exact ⟨fits,size⟩

/-- At n=w^15 and p=w^20 the third dimension supplies an actual
regular system of mass w^21. This passes the h=3 test and exceeds
the symmetric test by an unbounded factor in the sixth power. -/
theorem lifted_box_third_dimension_examples (w : ℕ) (large : 512 < w) :
    let n := w^15
    let p := w^20
    ∃ rows : Fin p → List (Fin n), Function.Injective rows ∧
      (∀ i, rows i ≠ [] ∧ (rows i).Nodup ∧ (rows i).length = w) ∧
      (∀ v, (occurrences (fun i => (rows i).toFinset) v).card = w^6) ∧
      (∀ k, IsEmpty (Bridge (Before rows) k)) ∧
      let M := ∑ i, (rows i).length
      M = w^21 ∧ 512*(n*p)^3*max n p < M^6 ∧
      M^20 = n^8*p^15 := by
  intro n p
  have pos : 0 < w := by omega
  obtain ⟨fits,size⟩ := lifted_box_third_dimension_size w pos
  have family := lifted_box_rows_at_modulus (w := w) (by omega) fits size
  rw [show w^6*w^14 = p by unfold p; ring,show w*w^14 = n by unfold n; ring] at family
  obtain ⟨rows,inj,valid,ok,mass,deg,_⟩ := family
  refine ⟨rows,inj,valid,deg,ok,?_⟩
  have eq : (∑ i, (rows i).length) = w^21 := mass.trans (by unfold p; ring)
  have le : n ≤ p := Nat.pow_le_pow_right pos (by decide : 15 ≤ 20)
  dsimp only
  rw [eq,max_eq_right le]
  refine ⟨rfl,?_,?_⟩
  · unfold n p
    convert Nat.mul_lt_mul_of_pos_right large (by positivity : 0 < w^125) using 1 <;> ring
  · unfold n p
    ring

theorem lifted_box_dimension_factor (h : ℕ) :
    h^h*3^((h+1)*(h+2))*2^((h+1)*(h+2)) ≤ 8^((h+1)*(h+2)) := by
  have small (k : ℕ) : k*3^(k+1) ≤ 4^(k+1) := by
    induction k with
    | zero => decide
    | succ k ih =>
      by_cases low : k < 3
      · interval_cases k <;> decide
      calc
        _ = (3*(k+1))*3^(k+1) := by rw [pow_succ 3 (k+1)]; ring
        _ ≤ (4*k)*3^(k+1) := Nat.mul_le_mul_right _ (by omega)
        _ = 4*(k*3^(k+1)) := by ring
        _ ≤ 4*4^(k+1) := Nat.mul_le_mul_left _ ih
        _ = _ := by rw [pow_succ 4 (k+1),mul_comm]
  have hpow := Nat.pow_le_pow_left (small h) h
  rw [mul_pow,← pow_mul,← pow_mul] at hpow
  rw [show 8 = 4*2 by decide,mul_pow 4 2]
  apply Nat.mul_le_mul_right
  rw [show (h+1)*(h+2) = (h+1)*h + (h+1)*2 by ring,pow_add,pow_add 4,
    ← mul_assoc]
  exact Nat.mul_le_mul hpow (Nat.pow_le_pow_left (by decide) _)

/-- A uniform factor two at every dimension, expressed without roots. -/
def LiftedPowerRange (n p M : ℕ) : Prop :=
  ∃ h : ℕ, 0 < h ∧ M^((h+1)*(h+2)) ≤ 2^((h+1)*(h+2))*n^(2*h+2)*p^(h*(h+2))

theorem exists_frozen_full_all_of_lifted_power_range {n p M : ℕ}
    (hn : 0 < n) (hp : 0 < p) (denseV : 8*n ≤ M) (denseP : 8*p ≤ M)
    (range : LiftedPowerRange n p M) :
    ∃ v ≤ n, ∃ t ≤ p, ∃ clean : Fin t → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      (∀ k, IsEmpty (Bridge (Before clean) k)) ∧
      M ≤ 8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨h,pos,cap⟩ := range
  apply exists_frozen_full_all_of_lifted_box_power hn hp denseV denseP pos
  rw [mul_pow,← mul_assoc]
  refine (Nat.mul_le_mul_left _ cap).trans ?_
  rw [← mul_assoc,← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (lifted_box_dimension_factor h))

/-- At every cutoff from two on, the power condition gives
a literal all-cutoff witness even below the dense range. -/
theorem regularization_literal_half_full_all_of_lifted_power_range {n p k : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i ≠ [] ∧ (paths i).Nodup) (half : HalfBridgeFree (Before paths) k)
    (two : 2 ≤ k) (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length)
    (density : LiftedPowerRange n p (∑ i, (paths i).length)) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ rows : Fin q → List (Fin v), Function.Injective rows ∧
      (∀ i, rows i ≠ [] ∧ (rows i).Nodup) ∧ (∀ cutoff, BridgeFree (Before rows) cutoff) ∧
      M ≤ 8*(∑ i, (rows i).length) ∧ (∑ i, (rows i).length) ≤ M ∧ frozenListCaps n p M rows := by
  by_cases low : (∑ i, (paths i).length) ≤ 8*max n p
  · exact regularization_literal_half_full_all_of_low_mass paths distinct valid half two hn hp dense low
  obtain ⟨v,hv,q,hq,rows,inj,nd,ok,mass,upper,caps⟩ :=
    exists_frozen_full_all_of_lifted_power_range hn hp (by omega) (by omega) density
  exact ⟨v,hv,q,hq,rows,inj,nd,fun _ j _ => ok j,mass,upper,caps⟩

/-- Indexed version with simultaneous full exclusion. -/
theorem regularization_list_half_full_all_of_lifted_power_range {n p k : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (half : HalfBridgeFree (Before paths) k) (two : 2 ≤ k) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (density : LiftedPowerRange n p (∑ i, (paths i).length)) :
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
    exists_frozen_full_all_of_lifted_power_range hn hp (by omega) (by omega) density
  exact ⟨v,hv,q,hq,rows,fun i => (nd i).2,fun _ j _ => ok j,mass,upper,caps⟩

/-- At feasible exact budgets, apply the test to the literal half
maximum. This keeps the original half benchmark in Lemma 39. -/
theorem localOrderDistinctExtremal_frozen_full_all_lifted_range {n p k : ℕ}
    (hn : 0 < n) (hp : 0 < p) (two : 2 ≤ k)
    (feasible : ∃ paths : Fin p → List (Fin n), Function.Injective paths ∧
      (∀ i, paths i ≠ [] ∧ (paths i).Nodup) ∧ HalfBridgeFree (Before paths) k) :
    ∃ paths : Fin p → List (Fin n), Function.Injective paths ∧
      (∀ i, paths i ≠ [] ∧ (paths i).Nodup) ∧ HalfBridgeFree (Before paths) k ∧
      (∀ other : Fin p → List (Fin n), Function.Injective other →
        (∀ i, other i ≠ [] ∧ (other i).Nodup) → HalfBridgeFree (Before other) k →
        (∑ i, (other i).length) ≤ ∑ i, (paths i).length) ∧
      let M := ∑ i, (paths i).length
      M ≤ 8*max n p ∨ M^6 ≤ 512*(n*p)^3*max n p ∨ LiftedPowerRange n p M →
      ∃ v ≤ n, ∃ q ≤ p, ∃ rows : Fin q → List (Fin v), Function.Injective rows ∧
        (∀ i, rows i ≠ [] ∧ (rows i).Nodup) ∧ (∀ cutoff, BridgeFree (Before rows) cutoff) ∧
        M ≤ 8*(∑ i, (rows i).length) ∧ (∑ i, (rows i).length) ≤ M ∧ frozenListCaps n p M rows := by
  obtain ⟨paths,distinct,valid,half,maximal,dense,_⟩ :=
    localOrderDistinctExtremal_isDense (k := k) true hp feasible
  refine ⟨paths,distinct,valid,half,maximal,?_⟩
  intro M h
  rcases h with low|sym|power
  · exact regularization_literal_half_full_all_of_low_mass paths distinct valid half two hn hp dense low
  · exact regularization_literal_half_full_all_of_symmetric_density paths distinct valid half two hn hp dense sym
  exact regularization_literal_half_full_all_of_lifted_power_range paths distinct valid half two hn hp dense power

end OnlineReachabilityPreservers
