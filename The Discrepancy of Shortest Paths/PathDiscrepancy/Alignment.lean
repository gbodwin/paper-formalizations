import PathDiscrepancy.Dyadic

/-! [14], Propositions 1 and 4, Lemma 5, in the parameter regime of
§6.1. The three external facts refer only to the original random grid.
We use the complete set of distinct directions, indexed in increasing
order. No assertion about planar paths enters the sampling hypothesis. -/
namespace PathDiscrepancy.Grid.Dyadic
open Finset
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def start (k i : ℕ) := i / count k
def direction (R : Type*) [Field R] (k i : ℕ) : R :=
  1 + ((i % count k : ℕ) : R) / mesh k
def loads (k : ℕ) (f : ℕ → ℕ → ℕ) :=
  gram (range (number k)) (bitMatrix (rows (layers k) (start k) f))

structure Sample (R : Type*) [Field R] [LinearOrder R] (k : ℕ) where
  ψ : ℕ → R
  f : ℕ → ℕ → ℕ
  shifts : ∀ i, i+1 < layers k → 0 < ψ (i+1)-ψ i ∧ ψ (i+1)-ψ i < 1
  nearest : ∀ i < number k, picks ψ (direction R k i) (layers k) (cap k) (f i)
  peak : ∀ v ∈ nodes (layers k) (height k), loads k f v v ≤ count k
  overlap : ∀ u v : Node, u ≠ v → gap u.1 v.1 * loads k f u v ≤
    max (16*mesh k*(4*k)) (gap u.1 v.1)

variable {k : ℕ}
theorem direction_bound (hk : 32 ≤ k) (i : ℕ) : direction R k i ≤ (cap k:R) := by
  have pos := (mesh_bounds hk).1
  have bound : i % count k ≤ (cap k-1)*mesh k :=
    Nat.lt_succ_iff.mp (Nat.mod_lt _ (Nat.succ_pos _))
  have le : ((i % count k : ℕ) : R) ≤ ((cap k-1 : ℕ):R)*mesh k := by exact_mod_cast bound
  have q : (0:R) < mesh k := Nat.cast_pos.mpr pos
  have big : 1 ≤ cap k := Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
  unfold direction
  apply (add_le_add_right ((div_le_iff₀ q).mpr le) 1).trans
  rw [Nat.cast_sub big,Nat.cast_one,add_sub_cancel]

theorem start_bound (i : ℕ) (hi : i < number k) : start k i < height k / 2 := by
  have e : height k / 2 = 2*layers k*cap k := by
    rw [height,show 4*layers k*cap k = 2*(2*layers k*cap k) by ring]
    omega
  rw [e]
  exact (Nat.div_lt_iff_lt_mul (by unfold count; omega : 0 < count k)).mpr hi

theorem live (hk : 32 ≤ k) : 1 < layers k ∧ 1 ≤ cap k ∧ 0 < number k := by
  have a := (large hk).1
  have b := (plentiful hk)
  have c := (logs hk).1
  have d : 0 < total k := (Nat.two_pow_pos k).trans_le c
  exact ⟨by omega,Nat.mul_pos (by decide) (Nat.pow_pos (by omega)),
    (Nat.mul_pos d (Nat.succ_pos k)).trans_le b⟩

theorem walk_lt (f : ℕ → ℕ) (i j d : ℕ) : ∀ x ∈ gridWalk f i j d, x.1 ≤ i+d := by
  induction d generalizing i j with
  | zero => simp [gridWalk]
  | succ d ih =>
    intro x hx
    rw [gridWalk] at hx
    rcases List.mem_cons.mp hx with rfl|m
    · dsimp; omega
    have := ih _ _ x m
    omega

theorem sample_input (hk : 32 ≤ k) (s : Sample R k) {n : ℕ} (hn : n ≤ total k) :
    ∃ h : Input R 1048576 2 n, 1 < h.L ∧ 1 ≤ h.D := by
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
    wide,show 1 ≤ 4*cap k by omega⟩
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
