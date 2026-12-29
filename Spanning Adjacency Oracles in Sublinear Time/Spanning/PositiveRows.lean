import Spanning.RegularLaw

/-! PDF pp. 21–23, Lemma 5.2. Round the row sample count after multiplying
by the real rate. In particular the rows do not use max(1,r) or ceil(r).
As in CP84, sample without replacement up to saturation. -/
namespace Spanning.Regular
open Color Finset
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K]
variable {n : ℕ} {G : Graph (Vertex n)} {D C r : K}

/- Finite double count for a row budget k. The mass threshold is B/k.
We clear the denominator, keeping the exact integer test k*m ≥ B. -/
omit [FloorSemiring K] in
theorem row_price {B k A H L c : ℕ}
    (dp : 0 < D) (rp : 0 < r) (cap : r ≤ (c:K)*D)
    (kp : 0 < k) (rate : r*B ≤ D*k)
    (center : (A:K)*D ≤ 426*(n:K)*c*L)
    (edges : k*H ≤ k*(n+A^2)+A^2*B) :
    D*r*H ≤ D*r*n + ((c:K)+1)*(426*(c:K)*L)^2*(n:K)^2 := by
  have h := (Nat.cast_le (α := K)).mpr edges
  push_cast at h
  have pos : 0 < (k:K) := by exact_mod_cast kp
  apply le_of_mul_le_mul_left _ pos
  calc
    _ = D*r*((k:K)*H) := by ring
    _ ≤ D*r*((k:K)*(n+(A:K)^2)+(A:K)^2*B) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = (k:K)*(D*r*n) + D*k*(A:K)^2*r + D*(A:K)^2*(r*B) := by ring
    _ ≤ (k:K)*(D*r*n) + D*k*(A:K)^2*(c*D) + D*(A:K)^2*(D*k) :=
      add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left cap (by positivity)))
        (mul_le_mul_of_nonneg_left rate (by positivity))
    _ = (k:K)*(D*r*n + ((c:K)+1)*((A:K)*D)^2) := by ring
    _ ≤ (k:K)*(D*r*n + ((c:K)+1)*(426*(n:K)*c*L)^2) := by
      gcongr
    _ = _ := by ring

def row_draws (n : ℕ) (C r : K) := ⌈C*r*(100*Nat.clog 2 n : ℕ)⌉₊

theorem row_rate (cp : 0 ≤ C) (dp : 0 < D) (rp : 0 < r) (n : ℕ) :
    r*((⌊C*D⌋₊*(100*Nat.clog 2 n) : ℕ) : K) ≤ D*(row_draws n C r : K) := by
  rw [Nat.cast_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_left (Nat.le_ceil _) dp.le)
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg cp dp.le))
      (Nat.cast_nonneg _)) rp.le).trans
  exact le_of_eq (by ring)

def row_runs (G : Graph (Vertex n)) (D C r : K) :=
  words (Vertex n) (range ⌈D⌉₊) ×ˢ pool G (row_draws n C r)

theorem sampled_good (s : Simple G) (hn : 1 < n) (p : Parameters G D C (max 1 r))
    (rp : 0 < r) {z : Choices n} (hz : z ∈ row_runs G D C r)
    (ok : z.1 ∉ badCenters G ⌈D⌉₊ ⌈C⌉₊)
    (hit : z.2 ∉ rowFailures G (between G (centers G ⌈D⌉₊ ⌈C⌉₊ z.1))
      (⌊C*D⌋₊*(100*Nat.clog 2 n)) (row_draws n C r) (row_draws n C r)) :
    guarantee5 G D C r z := by
  classical
  have cp := zero_lt_one.trans_le p.cp
  have dp := p.dp
  have le : r ≤ max 1 r := le_max_right _ _
  unfold guarantee5 result5
  dsimp only
  split
  · rename_i low
    obtain ⟨span,small⟩ := fallback_5 p low.le
    refine ⟨span,?_⟩
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left le dp.le)
      (Nat.cast_nonneg _)).trans
    exact small.trans ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
      (by positivity)) (by positivity)).trans (le_add_of_nonneg_left (by positivity)))
  obtain ⟨hc,he⟩ := mem_product.mp hz
  have hit' : RowHit (between G (centers G ⌈D⌉₊ ⌈C⌉₊ z.1))
      (⌊C*D⌋₊*(100*Nat.clog 2 n)) (row_draws n C r) z.2 :=
    Classical.byContradiction fun no => hit (mem_filter.mpr ⟨he,no⟩)
  have a := center_supply hc ok
  simp only [Fintype.card_fin] at a
  have all : Covered G (centers G ⌈D⌉₊ ⌈C⌉₊ z.1) :=
    spoke G (range (⌈D⌉₊-100*⌈C⌉₊*Nat.clog 2 n)) z.1
  refine ⟨regular_five all _ (stream_ok he),?_⟩
  have lp : 0 < Nat.clog 2 n := Nat.clog_pos (by decide) hn
  have kp : 0 < row_draws n C r := Nat.ceil_pos.mpr (by positivity)
  have v : Vertex n := ⟨0,by omega⟩
  have scale : ⌈D⌉₊ ≤ ⌈C⌉₊*n := by
    have h := ((margins p).2.2.2.2.1 v).trans
      (Nat.mul_le_mul_left _ ((deg_le G v).trans (card_le_univ _)))
    rwa [Fintype.card_fin] at h
  have cap := (le.trans p.bound).trans
    (mul_le_mul_of_nonneg_right (Nat.le_ceil _) dp.le)
  have bound := (Nat.cast_le (α := K)).mpr (small_centers scale lp a.2)
  push_cast at bound
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (sq_nonneg C)) (by positivity)))
  exact row_price dp rp cap kp (row_rate cp.le dp rp n)
    ((mul_le_mul_of_nonneg_left (Nat.le_ceil D) (Nat.cast_nonneg _)).trans bound)
    (five_count s he all a.1 hit')

open Classical in
theorem positive_lemma_5_2 (s : Simple G) (hn : 1 < n)
    (cp : 1 ≤ C) (dp : 0 < D) (rp : 0 < r) (bound : r ≤ C*D)
    (lower : ∀ v, D ≤ C*(deg G v:K)) (upper : ∀ v, (deg G v:K) ≤ C*D) :
    let E := row_runs G D C r
    E.Nonempty ∧ n^22*(E.filter fun z => ¬guarantee5 G D C r z).card ≤ E.card := by
  classical
  intro E
  let v : Vertex n := ⟨0,by omega⟩
  have pos : 0 < deg G v := by
    by_contra! h
    have a := lower v
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,mul_zero] at a
    exact dp.not_ge a
  have m : ∀ x, deg G x ≤ ⌊C*D⌋₊ := fun x => Nat.le_floor (upper x)
  have mp := pos.trans_le (m v)
  have lo : (1:K) ≤ deg G v := by exact_mod_cast (show 1 ≤ deg G v from pos)
  have p : Parameters G D C (max 1 r) :=
    ⟨cp,dp,le_max_left ..,max_le (lo.trans (upper v)) bound,lower,upper⟩
  obtain ⟨c,d,_,_,l,_⟩ := margins p
  refine ⟨(Fintype.piFinset_nonempty.mpr (fun _ => ⟨0,mem_range.mpr d⟩)).product
    (pool_live ..),?_⟩
  have hx := centers_ok G (by simpa using hn) d c (fun x =>
    (l x).trans (Nat.mul_le_mul_left _ (deg_le _ _)))
  rw [Fintype.card_fin] at hx
  let j := 100*Nat.clog 2 n
  let k := row_draws n C r
  let Y := fun w => rowFailures G (between G (centers G ⌈D⌉₊ ⌈C⌉₊ w)) (⌊C*D⌋₊*j) k k
  have jp : 0 < j := Nat.mul_pos (by decide) (Nat.clog_pos (by decide) hn)
  have hy : ∀ w ∈ words (Vertex n) (range ⌈D⌉₊), 2^(25*Nat.clog 2 n)*(Y w).card ≤
      n^2 * (pool G k).card := by
    intro w _
    have h := row_cover (G := G) (between G (centers G ⌈D⌉₊ ⌈C⌉₊ w)) (between_sub G _)
      (fun _ x _ => m x) mp jp (D := ⌊C*D⌋₊*j) (r := k) (k := k)
      (fun b e => e.trans_eq (Nat.mul_comm k b))
    rw [Fintype.card_fin] at h
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 25*Nat.clog 2 n ≤ j by unfold j; omega))).trans h
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n+1+n^2 by omega)
  rw [← Nat.mul_assoc,Nat.mul_comm (n+1+n^2)]
  apply (Nat.mul_le_mul_right _ (failure_factor hn)).trans
  apply le_trans _ (trials_bound hx hy)
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro z hz
  obtain ⟨live,no⟩ := mem_filter.mp hz
  by_contra h
  obtain ⟨a,e⟩ := trials_safe live h
  exact no (sampled_good s hn p rp live a e)

end Spanning.Regular
