import LightEFTSpanners.CorrectedBinaryScan

/-! Distance tests on a materialized matrix. This module proves
the cost after materialization in the binary RAM model. The array
layout uses a matrix, two distance rows and reserved scratch words.
All charged counters are proof instrumentation. -/
namespace LightEFTSpanners.Raw.Binary
open RationalDistance CorrectedRuntime
variable {n W b : ℕ}

def space (n : ℕ) := 4*n*n+8*n+64

def width (n b : ℕ) :=
  (space n).log2 + 1 + distanceWidth b n + 3*b+6

theorem width_addresses (n b : ℕ) : space n < 2^width n b :=
  (Nat.lt_log2_self (n:=space n)).trans_le
    (Nat.pow_le_pow_right (by decide) (by unfold width; omega))

theorem width_polynomial (n b : ℕ) :
    width n b ≤ space n + 1 + (1+n*(b+1)) + 3*b+6 := by
  unfold width distanceWidth
  have h := Nat.log2_le_self (space n)
  omega

def passes (W : ℕ) (M : Matrix n) (v : Fin n) : ℕ → Line n × ℕ :=
  Nat.rec (Vector.ofFn (fun u => if u = v then some (0,1) else none),n*arithmeticFee W)
    (fun _ prev =>
      let z := sweep W M prev.1
      (z.1,prev.2+z.2))

def short (W : ℕ) (M : Matrix n) (u v : Fin n) (limit : Fraction) : Bool × ℕ :=
  let r := passes W M v n
  (match r.1[u.val] with
    | none => false
    | some x => compareLE x limit, r.2+2*arithmeticFee W)

variable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (w : Key n → ℚ)
    (hw : ∀ e, Fits b (w e))
include hw

theorem passes_spec (v : Fin n) (i : ℕ) (hi : i ≤ n) :
    let W := width n b
    let r := passes W (matrix G w) v i
    let z := tableWork G w v i
    r.1 = line z.1 ∧ r.2 = z.2 * arithmeticFee W := by
  induction i with
  | zero =>
    refine ⟨?_,rfl⟩
    apply Vector.ext
    intro j hj
    change (Vector.ofFn (fun u : Fin n => if u = v then some (0,1) else none) : Line n)[j] = _
    simp only [tableWork_zero,table_zero,line,Vector.getElem_map,Vector.getElem_ofFn]
    split <;> rfl
  | succ i ih =>
    obtain ⟨he,hc⟩ := ih (by omega)
    have hd : ∀ u : Fin n, entryFits (width n b) (tableWork G w v i).1[u.val] := by
      intro u
      apply (table_fits G w hw v i u).widen
      have hmul := Nat.mul_le_mul_right (b+1) (show i ≤ n by omega)
      unfold width distanceWidth
      omega
    have hw' : ∀ e, Fits (width n b) (w e) := fun e => (hw e).widen (by unfold width; omega)
    obtain ⟨hs,ht⟩ := sweep_spec G w hw' _ hd
    rw [tableWork_succ]
    let W := width n b
    let r := passes W (matrix G w) v i
    change (sweep W (matrix G w) r.1).1 = _ ∧ r.2+(sweep W (matrix G w) r.1).2 = _
    dsimp only [r,W]
    rw [he,hc,hs,ht]
    exact ⟨rfl,(Nat.add_mul _ _ _).symm⟩

theorem short_spec (u v : Fin n) (t : ℚ) :
    let W := width n b
    let r := short W (matrix G w) u v (encode t)
    r.1 = shortTest G w u v t ∧ r.2 = distanceBudget n * arithmeticFee W := by
  obtain ⟨he,hc⟩ := passes_spec G w hw v n le_rfl
  simp only [short,he,hc,line,Vector.getElem_map,tableWork_value,tableWork_cost,shortTest]
  constructor
  · cases (table G w v n)[u.val] with
    | none => rfl
    | some x =>
      apply Bool.eq_iff_iff.mpr
      exact (compareLE_spec x t).trans decide_eq_true_iff.symm
  · unfold distanceBudget
    ring

omit hw in
theorem query_spec {xs : List (Row n)} {k : ℕ} {eps : ℚ} (hv : Valid xs) (he : Encoded xs b)
    (hk : k < 2^b) (heps : Fits b eps) (u v : Fin n) :
    let W := width n b
    let t := introStretch eps k * weight xs s(u,v)
    let r := short W (matrix G (weight xs)) u v (encode t)
    Fits W t ∧ r.1 = shortTest G (weight xs) u v t ∧
      r.2 = distanceBudget n * arithmeticFee W := by
  have hw := encoded_weight hv he
  exact ⟨(Fits.limit heps hk he.1 (hw _)).widen (by unfold width; omega),
    short_spec G _ hw u v _⟩

end LightEFTSpanners.Raw.Binary
