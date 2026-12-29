import PathDiscrepancy.Alignment

/-! P. 30, Lemma 6.10. Work with an arbitrary integral binary log b.
For k a power of two the original size is exactly 2^b. -/
namespace PathDiscrepancy.Grid.Dyadic
open Ordered Finset
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {k : ℕ}

theorem enough_rows (hk : 32 ≤ k) : total k * (4*k) ≤ number k := by
  have b : 2*(8192*k)*(4*k) ≤ cap k - 1 := by
    unfold cap
    apply Nat.le_sub_of_add_le
    nlinarith
  have c : 2*layers k*(4*k) ≤ count k := by
    calc
      _ ≤ 2*(8192*k*mesh k)*(4*k) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (mesh_bounds hk).2.2)
      _ = 2*(8192*k)*(4*k)*mesh k := by ring
      _ ≤ (cap k-1)*mesh k := Nat.mul_le_mul_right _ b
      _ ≤ _ := Nat.le_succ _
  unfold number
  refine le_trans ?_ (Nat.mul_le_mul_left _ c)
  exact le_of_eq (by unfold total height; ring)


theorem total_eq (k : ℕ) : total k = 2^20 * (2^k)^2 * k^2 := by
  unfold total height cap layers
  ring

theorem exact_log (h : ℕ) : total (2^h) = 2^(20 + 2^h * 2 + h*2) := by
  rw [total_eq,← pow_mul,← pow_mul,← pow_add,← pow_add]

theorem log_range (hk : 32 ≤ k) {b : ℕ} (low : 2^b ≤ total k) (high : total k < 2^(b+1)) :
    k+1 ≤ b ∧ b ≤ 4*k := by
  have a : 2^(k+1) ≤ total k := by
    rw [total_eq,pow_succ]
    have h1 : 2^k ≤ (2^k)^2 := Nat.le_self_pow (by decide) _
    have h2 : 0 < k^2 := Nat.pow_pos (by omega)
    rw [Nat.mul_comm _ 2]
    exact (Nat.mul_le_mul (by decide : 2 ≤ 2^20) h1).trans (Nat.le_mul_of_pos_right _ h2)
  have x := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (a.trans_lt high)
  have y := low.trans (logs hk).2
  exact ⟨by omega,(Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp y⟩

theorem peak_scale (hk : 32 ≤ k) {b : ℕ} (kb : k ≤ b) :
    total k * count k ≤ 65 * (total k*b*layers k) := by
  have m := (mesh_bounds hk).2.1
  have h : count k ≤ 65*b*layers k := by
    have a : (cap k-1)*mesh k ≤ 64*k*layers k := by
      apply (Nat.mul_le_mul_right _ (Nat.sub_le (cap k) 1)).trans
      unfold cap
      rw [show 262144*k^2*mesh k = 64*k*(4096*k*mesh k) by ring]
      exact Nat.mul_le_mul_left _ m
    have z : 0 < k*layers k := Nat.mul_pos (by omega) (Nat.two_pow_pos k)
    apply le_trans _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 65 kb))
    unfold count
    rw [Nat.mul_assoc 65]
    rw [Nat.mul_assoc 64] at a
    omega
  exact (Nat.mul_le_mul_left _ h).trans_eq (by ring)

theorem sample_data (hk : 32 ≤ k) (s : Sample R k) {n : ℕ} (hn : n ≤ total k) :
    ∃ h : Input R 1048576 2 n, h.L = layers k ∧ h.m = height k ∧ h.D = 4*cap k ∧
      h.M = count k ∧ h.P = range (number k) ∧ h.k = k ∧ h.F = 1024*k ∧ h.g = k := by
  obtain ⟨wide,big,pos⟩ := live hk
  have le : ∀ i, i+1 < layers k → s.ψ i ≤ s.ψ (i+1) :=
    fun i hi => (sub_pos.mp (s.shifts i hi).1).le
  have bd : cap k ≤ 4*cap k := by omega
  have over : 16*mesh k*(4*k) ≤ layers k := by
    apply le_trans _ (mesh_bounds hk).2.1
    rw [show 16*mesh k*(4*k) = 64*k*mesh k by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨⟨layers k,height k,4*cap k,cap k,count k,k,1024*k,k,start k,s.f,s.ψ,range (number k),
    hn,by omega,bd,?_,le,?_,?_,s.peak,?_,le_rfl,?_,?_,?_,?_,by omega,?_,?_,?_⟩,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · unfold height
    rw [show 4*layers k*cap k = 4*(layers k*cap k) by ring]
    omega
  · exact fun i hi => start_bound i (mem_range.mp hi)
  · intro i hi
    have small := direction_bound (R := R) hk i
    exact ⟨_,small,(s.nearest _ (mem_range.mp hi)).widen bd small le⟩
  · intro i _ u hu v hv
    by_cases eq : u = v
    · simp [eq,gap]
    apply (s.overlap u v eq).trans
    apply max_le over
    have bound : ∀ x ∈ rows (layers k) (start k) s.f i, x.1 < layers k := by
      intro x hx
      have h := walk_lt (s.f i) 0 (start k i) (layers k-1) x (List.mem_toFinset.mp hx)
      omega
    have bl := bound u hu
    have br := bound v hv
    unfold gap
    omega
  · rw [card_range]; exact plentiful hk
  · rw [card_range,number,height]; exact le_of_eq (by ring)
  · unfold height cap; exact le_of_eq (by ring)
  · rw [card_range]; exact pos
  · exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le k 1)).trans (logs hk).1
  · unfold cap; exact le_of_eq (by ring)
  · omega

end PathDiscrepancy.Grid.Dyadic

