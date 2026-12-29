import OptimalInner.InnerGraph
import OptimalInner.Product

namespace OptimalInner.Attach
open Core Site Band

variable {m ν f d n : ℕ} {a : Idx m} {i j : Fin ν} {π : ℕ → Site m ν}

def corePair (e : EdgeId m ν f) := asGrid m ν (edge e)

theorem core_inj : Function.Injective (corePair (m := m) (ν := ν) (f := f)) :=
  (asGrid_inj m ν).comp edge_inj

theorem off_tree (h : Size m ν f d) (t : Tag m ν) (l : Fin ν) (k : ℕ)
    (le : k < D m ν d) (s : Finset Pt) :
    ({route f t l k,route f t l (k+1)} : Finset (Site m ν)) ≠ asGrid m ν s := by
  intro eq
  have h₁ : route f t l k ∈ asGrid m ν s := eq ▸ Finset.mem_insert_self ..
  have h₂ : route f t l (k+1) ∈ asGrid m ν s := by rw [← eq]; simp
  obtain ⟨p,-,hp⟩ := Finset.mem_image.mp h₁
  obtain ⟨q,-,hq⟩ := Finset.mem_image.mp h₂
  have hl : l.val < 2^d := by rw [← h.power]; exact l.isLt
  exact tree_not_grid ((Tree.root_path (scale_pos h) hl).1 k le) hp.symm hq.symm

theorem core_at (h : Size m ν f d)
    (w : Runs (Edge f d) π n) (start : π 0 = branch (src a i) (Tree.root d))
    (stop : π n = branch (dst a j) (Tree.root d)) (short : n ≤ length m ν f d)
    (k : Fin f) :
    ({π (D m ν d+k.val),π (D m ν d+k.val+1)} : Finset (Site m ν)) =
      corePair ((a,i,j),k) := by
  obtain ⟨-,-,gridPart,-⟩ := claim_A_9 h w start stop short
  rw [gridPart _ k.isLt.le,Nat.add_assoc,gridPart _ k.isLt]
  simp only [corePair,asGrid,edge,vertex,Finset.image_insert,Finset.image_singleton]

/-- A.10 as a statement about every traversal of a critical root walk.
The edge determines the entire block and both roots, as well as its index.
This excludes occurrences in the two attached tree segments. -/
theorem claim_A_10 (h : Size m ν f d)
    (w : Runs (Edge f d) π n) (start : π 0 = branch (src a i) (Tree.root d))
    (stop : π n = branch (dst a j) (Tree.root d)) (short : n ≤ length m ν f d)
    (e : EdgeId m ν f) {r : ℕ} (hr : r < n)
    (hit : ({π r,π (r+1)} : Finset (Site m ν)) = corePair e) :
    e.1 = (a,i,j) ∧ r = D m ν d + e.2.val := by
  obtain ⟨en,first,-,last⟩ := claim_A_9 h w start stop short
  unfold length at en
  by_cases front : r < D m ν d
  · rw [first r front.le,first (r+1) front,
      show D m ν d-r = D m ν d-(r+1)+1 by omega, Finset.pair_comm] at hit
    exact (off_tree h (src a i) j _ (by omega) _ hit).elim
  by_cases back : D m ν d+f ≤ r
  · have hl := last (n-r) (by omega)
    have hr' := last (n-(r+1)) (by omega)
    rw [show n-(n-r) = r by omega] at hl
    rw [show n-(n-(r+1)) = r+1 by omega] at hr'
    rw [hl,hr',show D m ν d-(n-(r+1)) = D m ν d-(n-r)+1 by omega] at hit
    exact (off_tree h (dst a j) i _ (by omega) _ hit).elim
  let k : Fin f := ⟨r-D m ν d,by omega⟩
  have pos : D m ν d+k.val = r := by dsimp [k]; omega
  have eq := core_at h w start stop short k
  rw [pos,hit] at eq
  rw [core_inj eq]
  exact ⟨rfl,pos.symm⟩

theorem detour (h : Size m ν f d) {R : Site m ν → Site m ν → Prop}
    (sub : ∀ x y, R x y → Edge f d x y)
    (w : Runs R π n) (start : π 0 = branch (src a i) (Tree.root d))
    (stop : π n = branch (dst a j) (Tree.root d)) (k : Fin f)
    (missing : ∀ x y, ({x,y} : Finset (Site m ν)) = corePair ((a,i,j),k) → ¬R x y) :
    length m ν f d + 1 ≤ n := by
  by_contra! small
  have short : n ≤ length m ν f d := by omega
  have w' : Runs (Edge f d) π n := fun t ht => sub _ _ (w t ht)
  have eq := (claim_A_9 h w' start stop short).1
  unfold length at eq
  exact missing _ _ (core_at h w' start stop short k) (w _ (by have := k.isLt; omega))

end OptimalInner.Attach

/-! Explicit constants for the integral construction in A.1 and 6.7.
The mild growth condition is used only in the size upper bounds. -/
namespace OptimalInner.Attach
open Core Site

variable {m ν f d : ℕ}

theorem square (h : Size m ν f d) : (m : ℤ)*f = (ν : ℤ)^2 := by
  exact_mod_cast (show m*f = ν^2 by rw [← h.size,sq])

theorem depth_bounds (h : Size m ν f d) :
    64*(m : ℤ)^2*f ≤ (D m ν d : ℤ) ∧ (D m ν d : ℤ) ≤ 128*(m : ℤ)^2*f := by
  have hp : 2 ≤ ν := by
    rw [h.power]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) h.dpos
  have eq := Tree.depth_eq d (scale m ν)
  rw [← h.power] at eq
  have hi := congrArg (fun t : ℕ => (t : ℤ)) eq
  simp only [scale,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hi
  have hs := congrArg (fun t : ℤ => m*t) (square h)
  have hg := mul_le_mul_of_nonneg_right (show (2:ℤ) ≤ ν by omega)
    (mul_nonneg (Int.natCast_nonneg ν) (Int.natCast_nonneg m))
  have hn := mul_nonneg (Int.natCast_nonneg ν) (Int.natCast_nonneg m)
  unfold D scale
  constructor <;> linarith only [hi,hs,hg,hn]

theorem cardinalities (h : Size m ν f d) (large : d*m^3 ≤ ν) :
    (160000*(m : ℤ)^3*f^2 ≤ ((vertices m ν f d).card : ℤ) ∧
      ((vertices m ν f d).card : ℤ) ≤ 161024*(m : ℤ)^3*f^2) ∧
    (4*(m : ℤ)^4*f^2 ≤ ((pairs m ν f d).card : ℤ) ∧
      ((pairs m ν f d).card : ℤ) ≤ 961024*(m : ℤ)^4*f^2) := by
  obtain ⟨vl,vu⟩ := claim_A_7 h
  have hm : 0 < (m : ℤ) := by exact_mod_cast h.mpos
  have hn : 0 < (ν : ℤ) := by exact_mod_cast nu_pos h
  have lg : (d : ℤ)*m^3 ≤ ν := by exact_mod_cast large
  have bound := Product.inner_size hm hn (square h) lg
  have eq : (m : ℤ)^3*f^2 = m*(ν : ℤ)^4 := by
    calc
      _ = m*((m : ℤ)*f)^2 := by ring
      _ = _ := by rw [square h]; ring
  have el := Int.ofNat_le.mpr (edge_lower h)
  have eu := Int.ofNat_le.mpr (edge_upper h)
  have up := Int.ofNat_le.mpr vu
  simp only [treeCost,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add] at el eu up
  have eq' := congrArg (fun z : ℤ => 4*m^3*f*z) (square h)
  have m₁ := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ m by omega)
    (mul_nonneg (pow_nonneg hm.le 3) (sq_nonneg (f : ℤ)))
  refine ⟨⟨by exact_mod_cast vl,?_⟩,?_,?_⟩
  · linarith only [up,bound,eq]
  · linarith only [el,eq']
  · linarith only [eu,bound,eq,m₁]

theorem distance_bounds (h : Size m ν f d) {s t : Tag m ν} (ne : s ≠ t) :
    (∀ n, Travel (Edge f d) (branch s (Tree.root d)) (branch t (Tree.root d)) n →
      128*(m : ℤ)^2*f ≤ (n : ℤ)) ∧
    ∃ n, Travel (Edge f d) (branch s (Tree.root d)) (branch t (Tree.root d)) n ∧
      (n : ℤ) ≤ 1956*(m : ℤ)^2*f := by
  obtain ⟨lo,n,walk,up⟩ := all_pairs h ne
  obtain ⟨l,u⟩ := depth_bounds h
  have m₁ := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ m by have := h.mpos; omega)
    (mul_nonneg (Int.natCast_nonneg m) (Int.natCast_nonneg f))
  constructor
  · intro k w
    have hl := Int.ofNat_le.mpr (lo k w)
    rw [Nat.cast_mul,Nat.cast_ofNat] at hl
    linarith only [hl,l]
  · exact ⟨n,walk,by linarith only [up,u,m₁]⟩

end OptimalInner.Attach
