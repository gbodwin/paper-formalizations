import OnlineReachabilityPreservers.PrismVariance

/-! The low digits do not carry. The top digit is a residue of the
squared norm and can wrap under both of the positive multipliers. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Prism

variable {h a w q d : ℕ}

def Separates (w m : ℕ) (s : Fin d → ℕ) : Prop :=
  ∀ ⦃u v i j k⦄, 0 < u → u+v ≤ w-1 →
    u*s i + v*s j ≡ (u+v)*s k [MOD m] → i = k

private theorem unpack {b i j x y : ℕ} (hb : 0 < b) (hi : i < b) (hj : j < b)
    (e : i + b*x ≡ j + b*y [MOD b*q]) : i = j ∧ x ≡ y [MOD q] := by
  have low := e.of_dvd (dvd_mul_right b q)
  change (i + b*x) % b = (j + b*y) % b at low
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at low
  subst j
  exact ⟨rfl,Nat.ModEq.mul_left_cancel' hb.ne' (Nat.ModEq.add_left_cancel' i e)⟩

def radix (w a : ℕ) := (w-1)*a+1
def space (w h a q : ℕ) := (radix w a)^h*q

theorem slopes [Fact (Nat.Prime q)] (enough : d ≤ (a+1)^h)
    (size : h*a^2 < q) (width : w-1 < q) :
    ∃ s : Fin d → ℕ, Separates w (space w h a q) s := by
  classical
  let X := Fin h → Fin (a+1)
  have room : d ≤ Fintype.card X := by simpa [X,Fintype.card_fun] using enough
  let select : Fin d ↪ X := (Fin.castLEEmb room).trans (Fintype.equivFin X).symm.toEmbedding
  let point (i : Fin d) (j : Fin h) := (select i j).val
  have fit (i j) : point i j ≤ a := Nat.le_of_lt_succ (select i j).isLt
  have inj : Function.Injective point :=
    fun _ _ same => select.injective (funext fun j => Fin.ext (congrFun same j))
  let b := radix w a
  refine ⟨fun i => Behrend.map b (point i) + b^h * energy (point i),?_⟩
  intro u v i j k hu wt eq
  let left := u • point i + v • point j
  let right := (u+v) • point k
  have ld (l : Fin h) : left l < b := by
    change u*point i l + v*point j l < (w-1)*a+1
    apply Nat.lt_succ_of_le
    refine (Nat.add_le_add (Nat.mul_le_mul_left _ (fit _ _)) (Nat.mul_le_mul_left _ (fit _ _))).trans ?_
    rw [← add_mul]
    exact Nat.mul_le_mul_right _ wt
  have rd (l : Fin h) : right l < b := Nat.lt_succ_of_le (Nat.mul_le_mul wt (fit _ l))
  have digits : Behrend.map b left + b^h*(u*energy (point i)+v*energy (point j)) ≡
      Behrend.map b right + b^h*((u+v)*energy (point k)) [MOD b^h*q] := by
    unfold left right
    rw [map_add,map_nsmul,map_nsmul,map_nsmul]
    simp only [nsmul_eq_mul,Nat.cast_id]
    convert eq using 1 <;> first | rfl | ring
  have pb : 0 < b := Nat.succ_pos _
  obtain ⟨low,high⟩ := unpack (pow_pos pb h) (digit_map_lt_pow ld) (digit_map_lt_pow rd) digits
  have coords (l) : u*point i l + v*point j l = (u+v)*point k l :=
    congrFun (Behrend.map_injOn ld rd low) l
  apply inj
  rcases Nat.eq_zero_or_pos v with zero|pos
  · subst v
    exact funext fun l => Nat.eq_of_mul_eq_mul_left hu (by simpa using coords l)
  exact variance (fit i) (fit j) size hu pos (wt.trans_lt width) coords high

end OnlineReachabilityPreservers.Prism
