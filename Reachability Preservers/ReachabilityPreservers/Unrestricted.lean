import ReachabilityPreservers.HeightReduction
namespace ReachabilityPreservers.MDGC
open Finset Density

def width (n h : ℕ) :=
  if p : 0 < n ∧ 0 < h then
    ((range (n+1)).filter (fun k => n ≤ k^h)).min' (by
      refine ⟨n,mem_filter.mpr ⟨mem_range.mpr (by omega),Nat.le_self_pow p.2.ne' _⟩⟩)
  else 0

theorem width_bound {n h : ℕ} (hn : 0 < n) (hh : 0 < h) :
    0 < width n h ∧ n ≤ width n h ^ h ∧ width n h ^ h ≤ 2^h*n := by
  have z : width n h = ((range (n+1)).filter (fun k => n ≤ k^h)).min' (by
      refine ⟨n,mem_filter.mpr ⟨mem_range.mpr (by omega),Nat.le_self_pow hh.ne' _⟩⟩) := by
    simp only [width,hn,hh,and_self,↓reduceDIte]
  have u : width n h ∈ (range (n+1)).filter (fun k => n ≤ k^h) := by
    rw [z]
    exact min'_mem _ _
  obtain ⟨m,y⟩ := mem_filter.mp u
  have t : 0 < width n h := by
    by_contra! b
    rw [Nat.eq_zero_of_le_zero b,zero_pow hh.ne'] at y
    omega
  refine ⟨t,y,?_⟩
  by_cases b : width n h = 1
  · rw [b,one_pow]
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have p : (width n h-1)^h < n := by
    by_contra! l
    have e : width n h ≤ width n h-1 := z.le.trans (min'_le ((range (n+1)).filter (fun k => n ≤ k^h)) (width n h-1)
      (mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp m; omega),l⟩))
    omega
  apply (Nat.pow_le_pow_left (show width n h ≤ 2*(width n h-1) by omega) h).trans
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ p.le

def overhead (h : ℕ) := (8*h)^h * 2^h

variable {V : Type*} [LinearOrder V] [Fintype V] {G P H : Graph V}
    {X : Solutions V} {Y : Rounding.Tables V} {h b : ℕ}

theorem unrestricted (hn : 2 ≤ Fintype.card V) (hh : 0 < h) (tree : Solver G P h X)
    {Q : Graph V} (sub : Q ⊆ Density.active G P) (ne : Q.Nonempty) :
    rooted G Q (loss h Q.card*(8*h*width (Fintype.card V) h)) (result X h Q) := by
  obtain ⟨p,l,_⟩ := width_bound (n := Fintype.card V) (by omega) hh
  exact fixed_root (height_bound hn p l G P) tree sub ne le_rfl

variable [Nonempty V]

theorem approximation (hn : 2 ≤ Fintype.card V) (hb : 0 < b) (c : ℕ)
    (tree : Solver G P (3*b) X) (short : Rounding.Optimizer G P Y)
    (opt : SteinerOptimal G P H) :
    let n := Fintype.card V
    let Z := Joint.law G P c (Rounding.smallLaw G P Y (family X (3*b)) c)
    0 < Z.card ∧ (∀ A ∈ Z, Preserves G A P) ∧
    n^c * (Z.filter fun A =>
      coefficient b (Joint.excess (constant (3*b) c b (overhead (3*b))) b c) *
        n^(4*b+7) * H.card^(7*b) < A.card^(7*b)).card ≤ Z.card := by
  obtain ⟨p,l,k⟩ := width_bound (n := Fintype.card V) (h := 3*b) (by omega) (by positivity)
  apply ratio hn hb c (height_bound hn p l G P) _ tree short opt
  rw [mul_pow,overhead,mul_assoc]
  exact Nat.mul_le_mul_left _ k
end ReachabilityPreservers.MDGC
