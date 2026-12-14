import OnlineReachabilityPreservers.RaffleScale

/-! Leave a gap at the boundary of each band. Charge those gaps
against excess length rather than the full length. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Raffle
open Finset
variable {I : Type*} [Fintype I] {a b L : ℕ}

noncomputable def gap (a : ℕ) : Fin 32 := ⟨scale a % 32, Nat.mod_lt _ (by decide)⟩

noncomputable def band (s : Fin 32) (a : ℕ) := (scale a + (32-s.val))/32

theorem agree {s : Fin 32} (pa : 0 < a) (pb : 0 < b) (ha : gap a ≠ s) (hb : gap b ≠ s)
    (ab : 50*a ≤ 51*b) (ba : 50*b ≤ 51*a) : band s a = band s b := by
  have f := near pa ab
  have g := near pb ba
  have x : scale a % 32 ≠ s.val := fun eq => ha (Fin.ext eq)
  have y : scale b % 32 ≠ s.val := fun eq => hb (Fin.ext eq)
  unfold band
  omega

theorem cheap (d : I → ℕ) (L : ℕ) :
    ∃ s, 32*(∑ i, if gap (d i) = s then d i-L else 0) ≤ ∑ i, (d i-L) := by
  let cost (s : Fin 32) := ∑ i, if gap (d i) = s then d i-L else 0
  obtain ⟨s,_,low⟩ := exists_min_image univ cost univ_nonempty
  refine ⟨s,?_⟩
  calc
    _ = ∑ _ : Fin 32, cost s := by simp [cost]
    _ ≤ ∑ t, cost t := sum_le_sum low
    _ = _ := by unfold cost; rw [sum_comm]; simp

noncomputable def top (d : I → ℕ) (s : Fin 32) (i : I) :=
  (univ.filter fun l => band s (d l) = band s (d i)).sup d

theorem fit (d : I → ℕ) (s : Fin 32) (i : I) (pos : 0 < d i) :
    d i ≤ top d s i ∧ 10*top d s i ≤ 19*d i := by
  refine ⟨le_sup (f := d) (mem_filter.mpr ⟨mem_univ i,rfl⟩),?_⟩
  have part : top d s i ≤ 19*d i / 10 := by
    apply Finset.sup_le
    intro l m
    have eq := (mem_filter.mp m).2
    unfold band at eq
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 10)).mpr
      (by rw [mul_comm]; exact close pos (by omega))
  rw [mul_comm]
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 10)).mp part

theorem slots (d : I → ℕ) {p M : ℕ} (hp : 0 < p) (long : 8*p < M)
    (s : Fin 32) (positive : ∀ i, 0 < d i) (mass : ∑ i, d i ≤ M) :
    2*(∑ i, top d s i / (4*M/p)) ≤ p := by
  let L := 4*M/p
  change 2*(∑ i, top d s i / L) ≤ p
  have price : 10*(∑ i, top d s i / L)*L ≤ 19*M := by
    rw [mul_assoc,sum_mul,mul_sum]
    refine (sum_le_sum (g := fun i => 19*d i) fun i _ =>
      (Nat.mul_le_mul_left 10 (Nat.div_mul_le_self _ _)).trans
        (fit d s i (positive i)).2).trans ?_
    rw [← mul_sum]
    exact Nat.mul_le_mul_left _ mass
  have cover : 4*M < p*(L+1) := Nat.lt_mul_div_succ _ hp
  have pos : 0 < L := Nat.div_pos (by omega) hp
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [mul_assoc] at price ⊢
  rw [mul_add,mul_one] at cover
  omega

end OnlineReachabilityPreservers.Raffle
