import CandidateGraph
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring

namespace PathDiscrepancy.Ladder.Candidate
open Finset Extrema
variable {n k : ℕ} {F : Finset (Finset ℕ)} {d : ℤ}

noncomputable def count (ε : ℝ) := ⌈1 / ε⌉₊

theorem count_bounds {ε : ℝ} (pos : 0 < ε) : 0 < count ε ∧ 1 ≤ ε * count ε := by
  exact ⟨Nat.ceil_pos.mpr (one_div_pos.mpr pos),
    by rw [mul_comm]; exact (div_le_iff₀ pos).mp (Nat.le_ceil _)⟩

theorem real_stretch {ε : ℝ} (pos : 0 < ε) {a b : ℕ}
    (ratio : count ε * a ≤ (count ε + 1) * b) : (a : ℝ) ≤ (1+ε)*b := by
  obtain ⟨hk,small⟩ := count_bounds pos
  have step : (count ε : ℝ) * a ≤ ((count ε : ℝ) + 1) * b := by exact_mod_cast ratio
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < count ε by exact_mod_cast hk)
  rw [← mul_assoc, mul_add,mul_one]
  exact step.trans (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (by rw [mul_comm]; exact small)) (Nat.cast_nonneg _))

theorem path_claim (hn : 0 < n) (hk : 0 < k) (ok : fits n F)
    {p : List V} (hp : p ∈ family (n*k+1) (rows k F)) :
    p.Nodup ∧ p.toFinset ⊆ verts (n*k+1) ∧ p.IsChain (thin k) ∧
    approx (verts (n*k+1)) (thin k) k p ∧
    (Edges.edges p).Nodup ∧ Edges.row p ⊆ thinKeys n k ∧ (Edges.edges p).IsChain line ∧
    approx (thinKeys n k) line k (Edges.edges p) := by
  obtain ⟨X,h,s,rfl⟩ := unpack ok hp
  have w := thin_walk (k := k) X s (n*k+1)
  obtain ⟨a,b⟩ := stretch hn hk h s
  obtain ⟨nd,adj⟩ := companion _ (valid hp).1
  refine ⟨(valid hp).1,(support hp).1,w,?_,nd,thin_support hp w,adj,?_⟩
  · exact fun q sub chain => a q sub (chain.imp (fun _ _ edge => edge.1))
  exact fun q sub => b q (fun _ m => (key_iff.mp (sub m)).1)

/-- Signings on the finite edge set are exactly vertex signings of the
companion. Only values on the path's actual edge set enter the sum. -/
noncomputable def liftSign (c : thinKeys n k → Bool) (e : Sym2 V) :=
  if h : e ∈ thinKeys n k then c ⟨e,h⟩ else false

structure Certificate (n k : ℕ) (F : Finset (Finset ℕ)) (d : ℤ) : Prop where
  planar : planeGraphs ℝ (fun u v : verts (n*k+1) => thin k u v) ∧
    planeGraphs ℝ (fun a b : thinKeys n k => line a b)
  sizes : (verts (n*k+1)).card = 2*(n*k+1) ∧ (thinKeys n k).card ≤ 3*n*k+1 ∧
    (family (n*k+1) (rows k F)).card ≤ 2*(F.card+1)
  paths : ∀ p ∈ family (n*k+1) (rows k F),
    p.Nodup ∧ p.toFinset ⊆ verts (n*k+1) ∧ p.IsChain (thin k) ∧
    approx (verts (n*k+1)) (thin k) k p ∧
    (Edges.edges p).Nodup ∧ Edges.row p ⊆ thinKeys n k ∧ (Edges.edges p).IsChain line ∧
    approx (thinKeys n k) line k (Edges.edges p)
  lower : ∀ c : thinKeys n k → Bool, ∃ p ∈ family (n*k+1) (rows k F),
    d ≤ 2 * |∑ e ∈ Edges.row p, sign (liftSign c e)|

theorem certify (hn : 0 < n) (hk : 0 < k) (ok : fits n F) (h : hard n F d) :
    Certificate n k F d := by
  refine ⟨drawings ℝ n k,⟨(finite_counts _).1,?_,?_⟩,fun _ => path_claim hn hk ok,?_⟩
  · have sub : thinKeys n k ⊆ keys (n*k+1) := fun _ m => (key_iff.mp m).1
    apply (card_le_card sub).trans
    rw [(finite_counts _).2.2,mul_assoc 3]
    omega
  · exact (size _ _).trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ card_image_le))
  intro c
  obtain ⟨p,m,_,_,low⟩ := embed (transfer hk ok h) (liftSign c)
  exact ⟨p,m,low⟩

theorem all_subsets (hn : 0 < n) (hk : 0 < k) :
    Certificate n k (range n).powerset ((n:ℤ)/2) :=
  certify hn hk (fun _ m => mem_powerset.mp m) (exponential n)

theorem small_family (r : ℕ) (hk : 0 < k) :
    let N := 2^(2*r+6)
    ∃ A : Finset (Finset ℕ), A.card ≤ N ∧ Certificate N k A (2*(2:ℤ)^r) := by
  let N := 2^(2*r+6)
  obtain ⟨H,h⟩ := Hadamard.powers (2*r+6)
  let A := (range N).image (Hadamard.block N H)
  have ok : fits N A := by
    intro X m
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    exact filter_subset _ _
  have large : 4*(2*2^r)^2 ≤ N-1 := by
    have eq : N = 64*(2^r)^2 := by
      unfold N
      rw [pow_add,show 2*r = r*2 by omega,pow_mul]
      ring
    have pos : 0 < (2^r)^2 := Nat.pow_pos (Nat.two_pow_pos r)
    rw [mul_pow]
    omega
  have low : hard N A (2*(2:ℤ)^r) := by
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using hadamard_rows h large
  exact ⟨A,card_image_le.trans (card_range N).le,certify h.pos hk ok low⟩

end PathDiscrepancy.Ladder.Candidate
