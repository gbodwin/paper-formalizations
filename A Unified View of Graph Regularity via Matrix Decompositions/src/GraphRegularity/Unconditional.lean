import GraphRegularity.Optimization
noncomputable section
open Finset
open scoped Classical
namespace GraphRegularity.Dynamic
variable {V : Type} [Fintype V]

def enumerate (R : Mat V) : Cut V :=
  (univ.exists_max_image (fun C => |rect R C|) univ_nonempty).choose

theorem exact_ordinary : Oracle.Guarantee (enumerate (V:=V)) 1 := by
  intro R C
  rw [one_mul]
  exact (univ.exists_max_image (fun D => |rect R D|) univ_nonempty).choose_spec.2 C (mem_univ _)

def tree (V : Type) [Fintype V] [Nonempty V] := (balanced (V:=V)).choose

-- No external oracle is needed for correctness. The enumeration is exponential.
theorem additive [Nonempty V] (A : Mat V) (d : V → ℝ) {r : ℕ} {B ε m : ℝ}
    (hr : 0 < r) (h : Pseudo A d r B) (he : 0 < ε) (hm : 0 < m)
    (henough : 5*B < Real.sqrt r * (ε*m))
    (ok : ℕ → Prop) (maximise : Bool) :
    let T := solve A d (ε*m/5) enumerate (tree V) r ok maximise
    ∀ S, ok S.card → ok T.card ∧
      signed maximise (score A S) ≤ signed maximise (score A T) + ε*m := by
  intro T S hs
  have ht := (balanced (V:=V)).choose_spec
  have hd : 0 < mass d := sum_pos (fun i _ => h.1 i) univ_nonempty
  have hh := corollary17_oracle A d (ε*m/5) enumerate hr h hd (by positivity)
    (by linarith only [henough]) zero_le_one exact_ordinary (tree V) ht.2.1 ht.1 ok maximise S hs
  rw [show (4*(1:ℝ)+1)*(ε*m/5) = ε*m by ring] at hh
  exact hh

end GraphRegularity.Dynamic
