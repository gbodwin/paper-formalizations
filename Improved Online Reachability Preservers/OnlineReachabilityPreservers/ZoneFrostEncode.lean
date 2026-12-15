import OnlineReachabilityPreservers.ZoneFrostDigit

/-! Sort the score offsets below a padded height and choose a common unoccupied band. Its lower boundary gives the width and its upper boundary controls the grid size. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.RankMesh
open WindowPair Finset
variable {p q T L G : ℕ} {s u : Finset (Fin p)} {a : Fin q → Fin p → ℕ} {b : Fin p → ℕ}
open RankSchedule (Digit height)
abbrev LongCode (q T : ℕ) := RankPrefix.Code q (factor q*T) × Fin (q+1)
def level (c : LongCode q T) := c.1.2.1.val * T^(2^c.1.1.val) + c.2.val*span q T

def Fits (s : Finset (Fin p)) (a : Fin q → Fin p → ℕ) (b : Fin p → ℕ)
    (L : ℕ) (c : LongCode q T) (x : Fin p) :=
  let h := height s L
  level c + span q T ≤ h ∧ ∀ j,
    Match (a j x) (b x) L h (level c) (span q T) (RankPrefix.atRank c.1 j).1.val

theorem encode (pos : 0 < T) (top : ∀ i, b i ≤ rank s i)
    (small : s.card/L < 2^(T^(2^q))) (tall : pad q T ≤ height s L) (x : Fin p) :
    ∃ c : LongCode q T, Fits s a b L c x := by
  let h := height s L
  let H := h - pad q T
  have short : H < T^(2^q) :=
    (Nat.sub_le ..).trans_lt (Nat.log_lt_of_lt_pow' (by positivity) small)
  let d (j) := Nat.log 2 (b x/L - a j x/L)
  obtain ⟨σ,i,ok⟩ := RankPrefix.stop (fun j => H-d j) T
  let w := T^(2^i.val)
  have live : 0 < w := pow_pos pos _
  let base := H/w*w
  obtain ⟨r,gap⟩ := missing d base (span q T)
  let e := base+r.val*span q T
  have room : e + span q T ≤ h := by
    have below : base ≤ h - pad q T := Nat.div_mul_le_self ..
    have up := Nat.mul_le_mul_right (span q T) r.isLt
    rw [Nat.succ_mul] at up
    change pad q T ≤ h at tall
    unfold pad at *
    unfold e
    omega
  have tiny (j) (le : e ≤ d (σ j)) : h - d (σ j) < RankPrefix.room (factor q*T) i.val j.val := by
    apply expanded pos
    apply ok
    have := Nat.lt_mul_div_succ H live
    rw [mul_add,mul_one,mul_comm w] at this
    change H - d (σ j) < w
    unfold e base at le
    omega
  have bound (j) : d j ≤ h :=
    Nat.log_mono_right ((Nat.sub_le ..).trans (Nat.div_le_div_right ((top x).trans (rank_le ..))))
  choose f good using fun j => encode_digit (L:=L) (x:=a (σ j) x) (y:=b x)
    (bound _) (tiny j) (gap (σ j))
  have width : H/w < (factor q*T)^(2^q - 2^i.val) := by
    have old : H/w < T^(2^q-2^i.val) := by
      apply (Nat.div_lt_iff_lt_mul live).mpr
      unfold w
      rw [← pow_add,Nat.sub_add_cancel (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ i.isLt))]
      exact short
    exact old.trans_le (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (by unfold factor;omega)) _)
  refine ⟨(⟨i,⟨_,width⟩,σ,f⟩,r),room,?_⟩
  intro j
  have use := good (σ.symm j)
  rw [Equiv.apply_symm_apply] at use
  exact use

end OnlineReachabilityPreservers.RankMesh
