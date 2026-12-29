import Objective

/-! Sharper binary bounds for the constant-one graph solver. -/
namespace Shared
open Notes Sketch Certified Finset
variable {n d u i : ℕ} {D : Q n n}
def cap (n : ℕ) := max 1 (n*n)
def growth (n : ℕ) := 2 * cap n

/-- A common positive denominator and pointwise integer numerators. -/
def Grid (i : ℕ) (D : Q n n) : Prop :=
  ∃ d : ℕ, 0 < d ∧ d ≤ cap n ^ i ∧ ∃ Z : V n → V n → ℤ,
    ∀ x y, (d:ℚ) * D x y = (Z x y : ℚ) ∧ (Z x y).natAbs ≤ growth n ^ i

theorem cap_pos (n : ℕ) : 0 < cap n := Nat.succ_le_iff.mp (le_max_left _ _)
theorem cap_le (n : ℕ) : cap n ≤ growth n := by unfold growth; omega

theorem stay (h : Grid i D) : Grid (i+1) D := by
  obtain ⟨d,hd,hle,Z,hz⟩ := h
  have hc := cap_pos n
  exact ⟨d,hd,hle.trans (Nat.pow_le_pow_right hc (Nat.le_succ i)),Z,fun x y =>
    ⟨(hz x y).1,(hz x y).2.trans (Nat.pow_le_pow_right (hc.trans_le (cap_le n)) (Nat.le_succ i))⟩⟩

theorem advance (h : Grid i D) (S T : Finset (V n)) :
    Grid (i+1) (D - line D (qbox S T)) := by
  let a := S.card*T.card
  let M := qbox S T
  have hm : dot M M = (a:ℚ) := by
    apply Rat.cast_injective (α := ℝ)
    rw [dot_cast]
    unfold M a
    rw [embed_box,Reduction.box_energy]
    push_cast
    rfl
  by_cases ha : a = 0
  · change Grid (i+1) (D - line D M)
    rw [line,hm,ha,Nat.cast_zero,div_zero,zero_smul,sub_zero]
    exact stay h
  have ap := Nat.pos_of_ne_zero ha
  have aq : (a:ℚ) ≠ 0 := by exact_mod_cast ha
  have al : a ≤ cap n := by
    have hs : S.card ≤ n := by simpa [V] using card_le_univ S
    have ht : T.card ≤ n := by simpa [V] using card_le_univ T
    exact (Nat.mul_le_mul hs ht).trans (le_max_right _ _)
  obtain ⟨d,hd,hle,Z,hz⟩ := h
  let Y (x y : V n) := if x ∈ S ∧ y ∈ T then Z x y else 0
  let z := ∑ x, ∑ y, Y x y
  have he : (d:ℚ) * dot D M = (z:ℚ) := by
    simp only [dot,z,Int.cast_sum,mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    simp only [Y,M,qbox,Matrix.of_apply]
    split
    · simpa using (hz x y).1
    · simp
  have bound : z.natAbs ≤ cap n * growth n ^ i := by
    calc
      _ ≤ ∑ x : V n, (∑ y : V n, Y x y).natAbs := Int.natAbs_sum_le _ _
      _ ≤ ∑ _x : V n, ∑ _y : V n, growth n ^ i := by
        refine sum_le_sum fun x _ => (Int.natAbs_sum_le _ _).trans (sum_le_sum fun y _ => ?_)
        unfold Y
        split
        · exact (hz x y).2
        · simp
      _ = n*n * growth n ^ i := by simp [V,mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_right _ (le_max_right _ _)
  refine ⟨d*a,Nat.mul_pos hd ap,by rw [pow_succ]; exact Nat.mul_le_mul hle al,
    fun x y => (a:ℤ) * Z x y - if x ∈ S ∧ y ∈ T then z else 0,?_⟩
  intro x y
  constructor
  · change (↑(d*a):ℚ) * (D - line D M) x y = _
    rw [Matrix.sub_apply,line,Matrix.smul_apply,smul_eq_mul,hm]
    have heq := (hz x y).1
    push_cast
    simp only [M,qbox,Matrix.of_apply] at he ⊢
    split
    · rw [← heq,← he]
      field_simp
    · rw [← heq]
      ring
  · refine (Int.natAbs_sub_le _ _).trans ?_
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    have h1 := Nat.mul_le_mul al (hz x y).2
    have h2 : (if x ∈ S ∧ y ∈ T then z else 0).natAbs ≤ cap n * growth n ^ i := by
      split
      · exact bound
      · simp
    refine (Nat.add_le_add h1 h2).trans_eq ?_
    rw [pow_succ,show growth n ^ i * growth n = growth n ^ i * (2 * cap n) by rfl]
    ring

theorem winner (h : Grid i D) : Grid (i+1) (D - (oracle D 1).1) := by
  unfold oracle
  rcases (scan_spec D 1 (tuples n n 1) 0 0).2.1 with h0 | ⟨L,hL,hw⟩
  · rw [h0,sub_zero]; exact stay h
  · obtain ⟨hl,hr⟩ := mem_tuples.mp hL
    obtain ⟨M,rfl⟩ := List.length_eq_one_iff.mp hl
    obtain ⟨S,T,rfl⟩ := mem_rects.mp (hr M (by simp))
    rw [hw]
    simpa [fit] using advance h S T

theorem exact_loop (A : Q n n) (e : ℚ) (fuel i : ℕ) (B : Q n n) (h : Grid i (A-B)) :
    let t := loop A e (fun _ => 1) fuel i B
    Grid t.index (A-t.sketch) := by
  induction fuel generalizing i B with
  | zero => exact h
  | succ fuel ih =>
    rw [loop]
    split
    · exact h
    · exact ih (i+1) _ (by rw [← sub_sub]; exact winner h)

theorem start (E : EdgeList n) : Grid 0 (matrix E - 0) := by
  rw [sub_zero]
  refine ⟨1,by decide,by simp,fun x y => if edge E x y then 1 else 0,?_⟩
  intro x y
  simp only [matrix,Matrix.of_apply]
  split <;> simp

theorem exact_grid (E : EdgeList n) (e : ℚ) :
    let t := traceSolve (matrix E) e (fun _ => 1)
    Grid t.1.index (matrix E - t.1.sketch) := by
  dsimp only
  rw [(trace_spec _ _ _).1]
  exact exact_loop _ _ _ _ _ (start E)

theorem selector_loop (s : Reduction.Select n) (A : Q n n) (r : ℚ)
    (fuel : ℕ) (B : Q n n) (L : List (Q n n)) (h : Grid L.length (A-B)) :
    let t := Reduction.iterate s A r fuel B L
    Grid t.2.length (A-t.1) := by
  induction fuel generalizing B L with
  | zero => exact h
  | succ fuel ih =>
    rw [Reduction.iterate]
    split
    · exact h
    · apply ih
      rw [List.length_cons,← sub_sub]
      exact advance h _ _

theorem selected_grid (s : Reduction.Select n) (E : EdgeList n) (r : ℚ) :
    let t := Reduction.run s (matrix E) r
    Grid t.2.length (matrix E - t.1) :=
  selector_loop s _ _ _ _ [] (start E)

theorem reduced {q : ℚ} {z : ℤ} (hd : 0 < d) (h : (d:ℚ) * q = z) :
    q.num.natAbs ≤ z.natAbs ∧ q.den ≤ d := by
  have eq : q = Rat.divInt z d := by
    rw [Rat.divInt_eq_div,Int.cast_natCast]
    exact (eq_div_iff (by positivity : (d:ℚ) ≠ 0)).mpr (by rw [mul_comm,h])
  have hi : 0 < (d:ℤ) := by exact_mod_cast hd
  rw [eq,Rat.num_divInt,Rat.den_divInt,Int.sign_eq_one_of_pos hi,one_mul,
    ite_eq_right hi.ne',Int.natAbs_natCast]
  exact ⟨Int.natAbs_ediv_le_natAbs _ _,Nat.div_le_self _ _⟩

theorem entry {B : Q n n} {E : EdgeList n} (h : Grid i (matrix E - B)) (x y : V n) :
    (B x y).num.natAbs ≤ 2 * growth n ^ i ∧ (B x y).den ≤ cap n ^ i := by
  obtain ⟨d,hd,hc,Z,hz⟩ := h
  obtain ⟨he,hl⟩ := hz x y
  let a : ℤ := if edge E x y then d else 0
  have ha : a.natAbs ≤ d := by unfold a; split <;> simp
  have ee : (d:ℚ) * B x y = ((a - Z x y:ℤ):ℚ) := by
    rw [Int.cast_sub,← he,Matrix.sub_apply,mul_sub]
    have hx : (a:ℚ) = (d:ℚ) * matrix E x y := by
      unfold a
      simp [matrix,apply_ite Int.cast]
    rw [hx]
    ring
  obtain ⟨hn,hdn⟩ := reduced hd ee
  rw [two_mul]
  exact ⟨hn.trans ((Int.natAbs_sub_le _ _).trans (Nat.add_le_add
    (ha.trans (hc.trans (Nat.pow_le_pow_left (cap_le n) _))) hl)),hdn.trans hc⟩

theorem coefficient {B : Q n n} {E : EdgeList n} (h : Grid i (matrix E - B))
    (p : Pair (V n)) :
    (coeff B p).num.natAbs ≤ 2 * growth n ^ i ∧ (coeff B p).den ≤ cap n ^ i := by
  unfold coeff
  split
  · exact entry h _ _
  · rw [Rat.num_zero,Rat.den_zero]
    exact ⟨Nat.zero_le _,Nat.one_le_pow _ _ (cap_pos n)⟩

def digits (n i : ℕ) := 2 + ((growth n).log2+1)*i

theorem binary {B : Q n n} {E : EdgeList n} (h : Grid i (matrix E - B))
    (p : Pair (V n)) :
    (coeff B p).num.natAbs < 2^digits n i ∧ (coeff B p).den < 2^digits n i := by
  obtain ⟨hn,hd⟩ := coefficient h p
  have hp : growth n ^ i ≤ 2 ^ (((growth n).log2+1)*i) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_log2_self.le _
  have hc := (Nat.pow_le_pow_left (cap_le n) i).trans hp
  rw [digits,pow_add]
  have hx : 0 < 2 ^ (((growth n).log2+1)*i) := by positivity
  constructor <;> omega
end Shared
