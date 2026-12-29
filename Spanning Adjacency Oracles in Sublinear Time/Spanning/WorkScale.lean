import Spanning.WorkReal
import Spanning.ScanJoint
import Spanning.ScanRounding

namespace Spanning.Scan
open Color Multi Finset
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {n l j x : ℕ} {G : Graph (Vertex n)} {s d δ : K}

def oneLimit (n j : ℕ) (d δ s : K) :=
  ((Nat.clog 2 n:K)+1)*j*n*(32*min (d/δ) s+4)

theorem timely_bound (np : 0 < n) (lp : 0 < l) (jp : 0 < j) (δp : 0 < δ)
    (scale : δ ≤ 2*(l:K)) (sp : 0 ≤ s) (root : s^2 = d)
    (avg : (volume G:K) = n*d) (ok : timely G l j x) :
    (x:K) ≤ oneLimit n j d δ s := by
  have nn : (0:K) < n := by exact_mod_cast np
  have ll : (0:K) < l := by exact_mod_cast lp
  have jj : (1:K) ≤ j := by exact_mod_cast jp
  unfold timely at ok
  split at ok
  · rename_i large
    have y : d ≤ (l:K)^2 := by
      apply le_of_mul_le_mul_left _ nn
      rw [← avg];exact_mod_cast large
    have t := dense_side ll δp scale sp root y
    apply le_of_mul_le_mul_left _ ll
    calc
      _ ≤ ((Nat.clog 2 n:K)+1)*(16*j*(volume G:K)+4*j*l*n) := by exact_mod_cast ok
      _ ≤ ((Nat.clog 2 n:K)+1)*(16*j*(n*((l:K)*(2*min (d/δ) s)))+4*j*l*n) := by
        rw [avg]
        gcongr
      _ = _ := by unfold oneLimit;ring
  · rename_i small
    have y : (l:K)^2 ≤ d := by
      apply le_of_mul_le_mul_left _ nn
      rw [← avg];exact_mod_cast le_of_not_ge small
    have t := sparse_side ll δp scale sp root y
    have p : (l:K) ≤ 32*min (d/δ) s+4 := by linarith
    calc
      _ ≤ (n:K)*l := by exact_mod_cast ok
      _ = (1:K)*1*n*l := by ring
      _ ≤ oneLimit n j d δ s := by
        unfold oneLimit
        have u : (1:K) ≤ Nat.clog 2 n + (1:K) := le_add_of_nonneg_left (Nat.cast_nonneg _)
        exact mul_le_mul (mul_le_mul_of_nonneg_right
          (mul_le_mul u jj zero_le_one (by positivity)) nn.le) p ll.le (by positivity)

end Spanning.Scan
