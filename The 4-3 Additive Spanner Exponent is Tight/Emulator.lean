import Additive
/-! The emulator consequence on pages 3 and 16. The weights are arbitrary
nonnegative reals. Only the encoding in the proof uses finite precision. -/
namespace Emulator
open SimpleGraph AdditiveLB
open scoped Classical
noncomputable section
variable {n : ℕ}
abbrev Graph (n : ℕ) := SimpleGraph (Fin n)
abbrev Edge (n : ℕ) := Sym2 (Fin n)
abbrev Weight (n : ℕ) := Edge n → ℝ

/-- Two-sided additive error expressed on walks. The first clause realizes
the upper bound whenever the input distance is finite. The second applies to
every output walk, so disconnected pairs stay disconnected. -/
structure Models (G H : Graph n) (w : Weight n) (e : ℝ) : Prop where
  nonneg : ∀ a ∈ H.edgeSet, 0 ≤ w a
  upper : ∀ x y (d : ℕ), G.edist x y = ↑d → ∃ p : H.Walk x y, (p.edges.map w).sum ≤ d+e
  lower : ∀ x y (p : H.Walk x y), ∃ d : ℕ, G.edist x y = ↑d ∧ (d : ℝ) ≤ (p.edges.map w).sum + e

def bucket (n : ℕ) (x : ℝ) : Fin (2*n*n+2) :=
  ⟨min ⌊(n:ℝ)*x⌋₊ (2*n*n+1),Nat.lt_succ_of_le (min_le_right ..)⟩

theorem bucket_close {x y : ℝ} (hx : 0 ≤ x) (u : x ≤ 2*n)
    (same : bucket n x = bucket n y) : (n:ℝ)*y ≤ n*x+1 := by
  have le := Nat.floor_le (show 0 ≤ (n:ℝ)*x by positivity)
  have hb : ⌊(n:ℝ)*x⌋₊ ≤ 2*n*n := by
    exact_mod_cast le.trans (by nlinarith : (n:ℝ)*x ≤ 2*n*n)
  have eq := congrArg Fin.val same
  simp only [bucket] at eq
  have q : ⌊(n:ℝ)*x⌋₊ = ⌊(n:ℝ)*y⌋₊ := by omega
  have l := Nat.lt_floor_add_one ((n:ℝ)*y)
  rw [← q] at l
  linarith

theorem original_lt {G : Graph n} {x y : Fin n} {d : ℕ} (h : G.edist x y = ↑d) :
    d < n := by
  obtain ⟨p,_⟩ := exists_walk_of_edist_ne_top (h ▸ ENat.natCast_ne_top d : G.edist x y ≠ ⊤)
  have l := p.bypass.edist_le
  rw [h,ENat.natCast_le_natCast] at l
  simpa using l.trans_lt p.bypass_isPath.length_lt

variable {G F H : Graph n} {w v : Weight n} {e : ℝ}

theorem transfer (h : Models G H w e) (f : Models F H v e) (he : e ≤ n)
    (same : ∀ a ∈ H.edgeSet, bucket n (w a) = bucket n (v a))
    {x y : Fin n} {d : ℕ} (hd : G.edist x y = ↑d) :
    ∃ j : ℕ, F.edist x y = ↑j ∧ (j:ℝ) ≤ d+2*e+1 := by
  obtain ⟨p,hp⟩ := h.upper x y d hd
  let q := p.bypass
  have l : q.length < n := by simpa [q] using p.bypass_isPath.length_lt
  have pos : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt l
  have ld : (d:ℝ) < n := by exact_mod_cast original_lt hd
  have nonneg (r : H.Walk x y) : ∀ t ∈ r.edges.map w, (0:ℝ) ≤ t := by
    intro t ht
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
    exact h.nonneg _ (r.edges_subset_edgeSet ha)
  have small : (q.edges.map w).sum ≤ d+e :=
    ((p.edges_bypass_sublist_edges.map w).sum_le_sum (nonneg p)).trans hp
  have per (a : Edge n) (ha : a ∈ q.edges) : (n:ℝ)*v a ≤ n*w a+1 := by
    have m := q.edges_subset_edgeSet ha
    have b := List.single_le_sum (nonneg q) (w a) (List.mem_map.mpr ⟨a,ha,rfl⟩)
    exact bucket_close (h.nonneg a m) (by linarith) (same a m)
  have s := List.sum_le_sum (l := q.edges) (f := fun a ↦ (n:ℝ)*v a)
    (g := fun a ↦ (n:ℝ)*w a+1) per
  rw [List.sum_map_add,List.sum_map_mul_left,List.sum_map_mul_left,List.map_const',
    List.sum_replicate,Walk.length_edges,nsmul_eq_mul,mul_one] at s
  have l' : (q.length:ℝ) < n := by exact_mod_cast l
  have b : (q.edges.map v).sum ≤ (q.edges.map w).sum+1 := by
    apply le_of_mul_le_mul_left _ pos
    linarith
  obtain ⟨j,hj,lj⟩ := f.lower x y q
  exact ⟨j,hj,by linarith⟩

end
end Emulator
