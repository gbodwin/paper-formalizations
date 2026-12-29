import LocalError.Transfer

noncomputable section
namespace LocalError.Network
open SimpleGraph Finset
variable {V : Type} {N : Network V} {T : Finset (Sym2 V)}

def extra (N : Network V) (T : Finset (Sym2 V)) : ℕ :=
  ∑ e ∈ T, (⌈N.w e⌉₊ - 1)

def census (g : ℝ → ℕ) (w : ℝ) := ⌈w⌉₊ * g (w / ⌈w⌉₊)

theorem extraBound (N : Network V) (T : Finset (Sym2 V)) : (N.extra T : ℝ) ≤ N.weight T := by
  unfold extra weight
  rw [Nat.cast_sum]
  apply sum_le_sum
  intro e _
  rw [Nat.cast_sub (Nat.ceil_pos.mpr (N.pos e)),Nat.cast_one]
  linarith [Nat.ceil_lt_add_one (N.pos e).le]

theorem censusSmall (g : ℝ → ℕ) {w : ℝ} (hw : 0 < w) (hu : w ≤ 1) :
    census g w = g w := by
  have h : ⌈w⌉₊ = 1 := (Nat.ceil_eq_iff (by decide : 1 ≠ 0)).mpr (by simp [hw,hu])
  simp [census,h]

structure Split.Regular (D : N.Split) : Prop where
  right : D.b = N.w D.e / ⌈N.w D.e⌉₊
  small : D.b ≤ 1
  count : ⌈D.a⌉₊+1 = ⌈N.w D.e⌉₊
  same : D.a / ⌈D.a⌉₊ = D.b

theorem regularSplit (hv : N.Valid T) (h : ¬∀ e ∈ T, N.w e ≤ 1) :
    ∃ D : N.Split, D.e ∈ T ∧ D.Regular := by
  push Not at h
  obtain ⟨e,he,hw⟩ := h
  induction e using Sym2.ind with
  | _ u v =>
    let w := N.w s(u,v)
    let k := ⌈w⌉₊
    let b := w / (k : ℝ)
    let a := w - b
    have hk : 1 < k := Nat.lt_ceil.mpr (by simpa using hw)
    have hp : 0 < w := N.pos _
    have hkr : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hb : 0 < b := div_pos hp hkr
    have hb' : b ≤ 1 := (div_le_iff₀ hkr).mpr (by rw [one_mul]; exact Nat.le_ceil _)
    have ha : 0 < a := sub_pos.mpr (hb'.trans_lt hw)
    have ht : a + b = w := sub_add_cancel _ _
    have heq : (k : ℝ)*b = w := mul_div_cancel₀ w hkr.ne'
    have heq' : a = ((k : ℝ)-1)*b := by rw [sub_mul,one_mul,heq]
    have hc : ⌈a⌉₊ = k-1 := by
      apply (Nat.ceil_eq_iff (by omega : k-1 ≠ 0)).mpr
      rw [Nat.cast_sub (by omega : 1 ≤ k-1),Nat.cast_sub hk.le,Nat.cast_one]
      constructor
      · have hk' : (k : ℝ) < w+1 := Nat.ceil_lt_add_one hp.le
        linarith
      · have hl : 1 < (k : ℝ) := by exact_mod_cast hk
        nlinarith
    refine ⟨⟨u,v,N.G.mem_edgeSet.mp (hv _ he),a,b,ha,hb,ht⟩,he,rfl,hb',?_,?_⟩
    · exact (show ⌈a⌉₊ + 1 = k by omega)
    · change a / ⌈a⌉₊ = b
      rw [hc,Nat.cast_sub hk.le,Nat.cast_one]
      have hl : 1 < (k : ℝ) := by exact_mod_cast hk
      exact (div_eq_iff (by linarith : (k : ℝ)-1 ≠ 0)).mpr (heq'.trans (mul_comm _ _))

variable [DecidableEq V] {D : N.Split}

theorem Split.Regular.decrease (h : D.Regular) (he : D.e ∈ T) :
    D.net.extra (D.expand T) + 1 = N.extra T := by
  have hb : ⌈D.b⌉₊ = 1 :=
    (Nat.ceil_eq_iff (by decide : 1 ≠ 0)).mpr (by simp [D.rightPos,h.small])
  have ha := Nat.ceil_pos.mpr D.leftPos
  unfold extra
  rw [D.sumExpand (fun w => ⌈w⌉₊ - 1) T,
    ← sum_erase_add T (fun e => ⌈N.w e⌉₊ - 1) he]
  have := h.count
  omega

theorem Split.Regular.pieces (h : D.Regular) (he : D.e ∈ T) (g : ℝ → ℕ) :
    (∑ e ∈ D.expand T, census g (D.net.w e)) = ∑ e ∈ T, census g (N.w e) := by
  rw [D.sumExpand (census g) T,← sum_erase_add T (fun e => census g (N.w e)) he,
    ← add_assoc, add_comm _ (∑ e ∈ T.erase D.e, census g (N.w e)),
    censusSmall g D.rightPos h.small]
  unfold census
  rw [h.same,← h.right,← h.count,add_mul,one_mul]
end LocalError.Network
