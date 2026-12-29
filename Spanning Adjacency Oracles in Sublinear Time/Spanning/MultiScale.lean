import Spanning.JointScales
import Spanning.Cutoff

/-! General-graph size and stretch for occupied dyadic scales. The
failure event is joint, including both the recorded and implicit edges. -/
namespace Spanning.Multi
open Finset Color
variable {n : ℕ} {G : Graph (Vertex n)}

theorem general_spanner (s : Simple G) (hn : 2 ≤ n) (m : Mode) (r : ℕ) :
    let b := base m n
    let δ := delta G hn b
    let ell := ellAt G b
    let j := 100*Nat.clog 2 n
    (productSpace G ell r j).Nonempty ∧ Fintype.card (Axis G b) ≤ Nat.clog 2 n+1 ∧
      n^95 * (failures G m ell δ r j).card ≤ (productSpace G ell r j).card := by
  intro b δ ell j
  have bp : 0 < b := (base_spec m hn).1
  have t : Threshold G b δ := cutoff_threshold G hn b
  have jp : 0 < j := Nat.mul_pos (by decide) (Nat.clog_pos (by decide) hn)
  have p : ∀ i, 0 < ell i := positive bp
  have num := axis_count G b
  refine ⟨product_live G p r j,num,?_⟩
  exact high_confidence hn num
    (joint_scales s (cutoff_exact G hn m) (occupied_cover bp t) p jp bounded (lower t) r)

theorem three_size {b r j : ℕ} (hn : 2 ≤ n)
    {u : Axis G b → Choices n}
    (h : result G .three (ellAt G b) (delta G hn b) r j u) :
    let δ := delta G hn b
    let H := output G .three (ellAt G b) δ r j u
    Spanner G H 3 ∧
      r*δ*H.card ≤ 4*r*n^2 + (Nat.clog 2 n+1) *
        ((r*δ)*n + 20*n^2*j*r + 10*n^2*j*δ) :=
  ⟨h.1,h.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (axis_count G b)) _)⟩

theorem five_size {b r j : ℕ} (hn : 2 ≤ n)
    {u : Axis G b → Choices n}
    (h : result G .five (ellAt G b) (delta G hn b) r j u) :
    let δ := delta G hn b
    let H := output G .five (ellAt G b) δ r j u
    Spanner G H 5 ∧
      r*δ^2*H.card ≤ 4*r*n^2 + (Nat.clog 2 n+1) *
        ((r*δ^2)*n + 400*n^2*j^2*r + 200*n^2*j^2*δ) :=
  ⟨h.1,h.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (axis_count G b)) _)⟩

end Spanning.Multi
