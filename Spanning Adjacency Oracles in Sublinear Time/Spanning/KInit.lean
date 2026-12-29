import Spanning.KSeries

namespace Spanning.CertRead
open Memory Sampling Sampling.Machine Memory.Register Memory.Bounds State Finset
variable {n L R k b : ℕ}

/-- Per-stage initialization can use uninitialized banks. The
certificate does not preload degrees or enumerate residual edges. -/
theorem setup_stage (h : Limits n L R) (I : Input n) (o : Order n)
    (a : Initial n L) (old : Banks n L) :
    let q := (degreePass (List.finRange n) a 0).run I
    let t := refresh old (initialState o.base q.1.val) (loaded q.1.val) o 0
    q.2 = n ∧ loaded q.1.val = I.degree ∧
      Frame.mk 0 t.val RAM.nilHeap = beginStage I o L ∧
      q.1.steps+t.steps+8 ≤ setupFee n L := by
  intro q t
  obtain ⟨d,i,w,c⟩ := init_loaded h I o.base a
  refine ⟨c,d,?_⟩
  unfold t q
  rw [i,d,w]
  obtain ⟨e,le⟩ := refresh_ok h old (blank o.base) I.degree o 0
  have tags : Tags L (blank o.base) := fun _ => small L
  have b := Single.build_time h o _ tags I (Nat.zero_le _)
  rw [beginStage,e,setupFee]
  exact ⟨rfl,Nat.add_le_add_right (Nat.add_le_add le_rfl (le.trans b)) _⟩

theorem batch_capacity (h : Limits n L R) (ks : k ≤ n) (yes : b < L) :
    Fits L (lengthAt (k*R) (L*99) b) := by
  obtain ⟨_,ls,ns,rs⟩ := h.basic
  have scale : 2^(b+1) ≤ 2^L := Nat.pow_le_pow_right (by decide) yes
  have lo := Nat.two_pow_pos L
  have kl := ks.trans ns
  have ll := ls.trans ns
  apply smaller (fits_pow (k := 5) (by decide))
  rw [lengthAt]
  calc
    _ ≤ (2*2^L)*(2^L*(2*(2^L)^2))*(2^L*99) :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) (Nat.mul_le_mul kl rs)) (Nat.mul_le_mul_right _ ll)
    _ = 396*(2^L)^5 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

end Spanning.CertRead
