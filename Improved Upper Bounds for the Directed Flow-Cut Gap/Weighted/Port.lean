import Weighted.Vertex
namespace Directed.Weighted
open Finset Edge
variable {V E K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
def bucket (x : K) : (k : ℕ) → Fin (k+1)
  | 0 => 0
  | k+1 => if x ≤ 2^(k+1) then (bucket x k).castSucc else Fin.last (k+1)
omit [IsStrictOrderedRing K] in
theorem bucket_spec (x : K) (k : ℕ) (h0 : 1 ≤ x) (h1 : x ≤ 2^(k+1)) :
    2^(bucket x k).val ≤ x ∧ x ≤ 2*2^(bucket x k).val := by
  induction k with
  | zero => simpa [bucket] using And.intro h0 h1
  | succ k ih =>
    rw [bucket]
    split
    next h => exact ih h
    next h =>
      simp only [Fin.val_last]
      exact ⟨(lt_of_not_ge h).le,by rw [pow_succ _ (k+1),mul_comm] at h1; exact h1⟩

abbrev Space (V : Type) (k : ℕ) := V ⊕ (V × Fin (k+1))
def portsFor (g : Graph V E) (k : ℕ) (w : E → K) : Ports g (V × Fin (k+1)) :=
  ⟨fun e => (g.src e,bucket (2^k*w e+1) k),Prod.fst,fun _ => rfl⟩
def levels (V K : Type) [Field K] (k : ℕ) : Space V k → K :=
  Sum.elim (fun _ => 0) (fun z => 4*(2^z.2.val-1)/2^k)

theorem ports_spec (g : Graph V E) (k : ℕ) (w : E → K)
    (hw : ∀ e, 0 ≤ w e) (h1 : ∀ e, w e ≤ 1) :
    let p := portsFor g k w
    let d := levels V K k
    (∀ j, 0 ≤ d j) ∧ (∀ e, 2*w e ≤ d (p.port e) + 2/2^k) ∧
      (∀ e, d (p.port e) ≤ 4 * w e) := by
  have hq : (1 : K) ≤ 2^k := one_le_pow₀ (by norm_num)
  have hp : (0 : K) < 2^k := zero_lt_one.trans_le hq
  have ht (e : E) : 1 ≤ 2^k*w e + 1 ∧ 2^k*w e + 1 ≤ 2^(k+1) := by
    constructor
    · exact le_add_of_nonneg_left (mul_nonneg hp.le (hw e))
    · rw [pow_succ]
      linarith [mul_le_mul_of_nonneg_left (h1 e) hp.le]
  let i := fun e => bucket (2^k*w e+1) k
  have hi := fun e => bucket_spec _ k (ht e).1 (ht e).2
  intro p d
  refine ⟨?_,?_,?_⟩
  · rintro (v|⟨v,j⟩)
    · exact le_rfl
    · change 0 ≤ 4*((2:K)^j.val-1)/2^k
      exact div_nonneg (mul_nonneg (by norm_num)
        (sub_nonneg.mpr (one_le_pow₀ (by norm_num : (1:K) ≤ 2)))) hp.le
  · intro e
    change 2 * w e ≤ 4 * (2^(i e).val-1)/2^k + 2/2^k
    rw [← add_div,le_div_iff₀ hp]
    linarith [(hi e).2]
  · intro e
    change 4 * (2^(i e).val-1)/2^k ≤ 4*w e
    rw [div_le_iff₀ hp]
    linarith [(hi e).1]


@[instance_reducible]
def decideArc [Fintype V] [Fintype E] [DecidableEq V] {g : Graph V E} {k : ℕ}
    (p : Ports g (V × Fin (k+1))) : DecidableRel p.arc :=
  fun x y => by cases x <;> simp only [Ports.arc] <;> infer_instance
end Directed.Weighted
