import Switch.Family
/- Independent interface check for the actual near-full family.
The only inputs from the two main arguments are the B.8 construction,
its density estimate, the identified-tree transfer and isolate padding. -/
namespace VeryFaulty.Unit.Review36
open Switch
set_option exponentiation.threshold 5000000
set_option maxHeartbeats 1000000
variable {a n h m : ℕ}

theorem adjacent (ha : 2^712 ≤ a) :
    scale (a+1)^180001 ≤ scale a ^ 190000 := by
  have cmp : base (a+1)^32 ≤ base a ^ 33 := by
    calc
      _ ≤ (2 * base a)^32 := Nat.pow_le_pow_left (by unfold base; omega) _
      _ = 2^32 * base a^32 := mul_pow _ _ _
      _ ≤ base a * base a ^32 := Nat.mul_le_mul_right _ (by unfold base; omega)
      _ = _ := (pow_succ' _ 32).symm
  unfold scale
  rw [← pow_mul,← pow_mul]
  calc
    _ ≤ base (a+1) ^ (32*(5626*(a+1))) :=
      Nat.pow_le_pow_right (by unfold base; omega) (by omega)
    _ = (base (a+1)^32) ^ (5626*(a+1)) := pow_mul _ _ _
    _ ≤ (base a^33) ^ (5626*(a+1)) := Nat.pow_le_pow_left cmp _
    _ ≤ _ := by
      rw [← pow_mul]
      apply Nat.pow_le_pow_right (by unfold base; omega)
      have h : 100 ≤ a := by omega
      linarith only [h]

theorem bracket (ha : 2^712 ≤ a) (hn : scale a ^ 180001 ≤ n) :
    ∃ b, a ≤ b ∧ scale b ^ 180001 ≤ n ∧ n ≤ scale b ^ 190000 := by
  let f (b : ℕ) := scale b ^ 180001 ≤ n
  have ub : a ≤ n :=
    (params (show 4 ≤ a by omega)).2.2.1.trans ((Nat.le_pow (by decide)).trans hn)
  let b := Nat.findGreatest f n
  have lo : a ≤ b := Nat.le_findGreatest (P := f) ub hn
  refine ⟨b,lo,Nat.findGreatest_spec (P := f) ub hn,?_⟩
  apply le_trans _ (adjacent (ha.trans lo))
  by_cases fit : b+1 ≤ n
  · have t : ¬ f (b+1) := Nat.findGreatest_is_greatest (Nat.lt_succ_self b) fit
    exact le_of_not_ge t
  exact (le_trans (by omega : n ≤ b+1)
    (params (show 4 ≤ b+1 by omega)).2.2.1).trans (Nat.le_pow (by decide))

theorem attach (hh : 85 ≤ h)
    (w : Realizes (h^180000) (h^89998) (h^119998) m (h^2))
    (fit : h^180001 ≤ n) :
    ∃ Z : OracleFamily, Fintype.card Z.V = n ∧ Z.Requires h m := by
  classical
  obtain ⟨V,I,J,D,cv,ci,cj,cd,G,O,X,Y,x,y,L,s,i,j,k,hx,hy,ne,_,_,_,c,_⟩ := w
  have hi : Fintype.card I*h^2 ≤ h^90000 := by rw [i,← pow_add]
  have hj : Fintype.card J ≤ (2*h^60000)*h^59998 := by
    rw [j,mul_assoc,← pow_add]
    exact Nat.le_mul_of_pos_left _ (by decide)
  have sp : h^59998*h^2 < 2*h^60000 := by
    rw [← pow_add]
    have : 0 < h^60000 := by positivity
    change h^60000 < 2*h^60000
    omega
  obtain ⟨Z,sz,r⟩ := AB.glue hx hy ne c (β := h) (by nlinarith) (by positivity)
    (by positivity) hi hj sp
  rw [k] at r
  apply OracleFamily.resize r
  apply sz.trans
  rw [s]
  calc
    _ = 85*h^180000 := by ring
    _ ≤ h*h^180000 := Nat.mul_le_mul_right _ hh
    _ = h^180001 := by ring
    _ ≤ _ := fit

/-- Check Theorem 3.6 at every large size using the very same sequence
as the witness of Switch.lemmaB8. No black-box oracle lower bound. -/
theorem audited :
    ∃ N : ℕ, ∀ n ≥ N, ∃ (Z : OracleFamily) (β : ℕ),
      Fintype.card Z.V = n ∧ n ≤ β^190000 ∧
      ∀ (State : Type) [Fintype State] (bits : ℕ), Fintype.card State < 2^(bits+1) →
        ∀ (enc : Edges Z.V → State) (dec : State → Edges Z.V → Set ℕ),
          (∀ r, Approx enc dec (Z.E r) Z.s Z.t 3 β) → n^21 ≤ bits^20 := by
  obtain ⟨b,density⟩ := near 20 (by decide)
  let a := max b (2^712)
  have ha : 2^712 ≤ a := le_max_right _ _
  refine ⟨scale a ^ 180001,fun n hn => ?_⟩
  obtain ⟨i,u,lo,hi⟩ := bracket ha hn
  have big := ha.trans u
  have hh : 85 ≤ scale i := le_trans (by omega : 85 ≤ i)
    (params (show 4 ≤ i by omega)).2.2.1
  obtain ⟨Z,sz,r⟩ := attach hh (realizeLarge big) lo
  refine ⟨Z,scale i,sz,hi,?_⟩
  intro State inst bits hs enc dec ok
  have bitsBound := r State bits hs enc dec ok
  apply le_trans _ (Nat.pow_le_pow_left bitsBound 20)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < scale i ^ 180000 by positivity)
  apply le_trans _ (density i ((le_max_left _ _).trans u))
  dsimp only
  calc
    _ ≤ scale i ^ 180000 * (scale i ^ 190000)^21 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hi _)
    _ ≤ _ := by
      rw [← pow_mul,← pow_add,← pow_add,← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by decide)
end VeryFaulty.Unit.Review36
