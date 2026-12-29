import Outer.Call
namespace Directed.Outer
open Weighted Finset
variable {V E : Type} [Fintype V] [LinearOrder V] [Fintype E]
  (G : V → V → Prop) [DecidableRel G] (g : Edge.Graph V E) (D : Finset (V × V))

theorem vertex_run {c w : V → ℚ} (C : ℕ) (hn : 1 ≤ Fintype.card V)
    (hc : ∀ i, 0 ≤ c i) (hw : ∀ i, 0 ≤ w i) {r s : ℚ}
    (hr : 1 ≤ r) (hi : (Fintype.card V:ℚ) ≤ r^3) (hs : 0 ≤ s) (hW : ∑ i, w i ≤ s^2) :
    let n := Fintype.card V
    let h := room n 0
    let b := vertices G c w C
    Good C n (Weighted.bound n) b.plan (Cuts G w) (Quality n c w r s) ∧
    b.plan.bits C ≤ Serial.tapeBound h C ∧
    (∀ t, (b.execute t).1 = ((vertex G c w C).run t).1) ∧
    ∀ t, t.length = b.plan.bits C → (b.execute t).2 ≤ total h C (vertexFee h) := by
  intro n h b
  have a : Directed.budget n ≤ Weighted.bound n := by
    unfold Weighted.bound Directed.budget
    have := expansion n
    gcongr
  have z := (room_spec n 0).1
  exact finish (vertices_ok G C hc hw (a.trans z)) (Weighted.vertex_main G C hn hc hw hr hi hs hW) z

theorem edge_run {c w : E → ℚ} (C : ℕ) (hn : 1 ≤ Fintype.card V)
    (hc : ∀ i, 0 ≤ c i) (hw : ∀ i, 0 ≤ w i) {r s : ℚ}
    (hr : 1 ≤ r) (hi : (Fintype.card V:ℚ) ≤ r^3) (hs : 0 ≤ s) (hW : ∑ i, w i ≤ s^2) :
    let n := Fintype.card V
    let h := room n (Fintype.card E)
    let b := edges g c w C
    Good C n (Weighted.bound n) b.plan (Edge.Cuts g w) (Quality n c w r s) ∧
    b.plan.bits C ≤ Serial.tapeBound h C ∧
    (∀ t, (b.execute t).1 = ((edge g c w C).run t).1) ∧
    ∀ t, t.length = b.plan.bits C → (b.execute t).2 ≤ total h C (edgeFee h) :=
  finish (edges_ok g C hc hw) (Weighted.edge_main g C hn hc hw hr hi hs hW) (room_spec ..).1

theorem vertex_app {s : LP V ↥D V} {c : V → ℚ} {a d : ℕ}
    (alg : ExactLP s a d) (hc : ∀ i, 0 ≤ c i) (C : ℕ) (hn : 1 ≤ Fintype.card V) :
    let n := Fintype.card V
    let h := room n 0
    Guarantee n C h (objectiveSize c+2) a d (vertexFee h) (rows G D) c
      (call s (vertexRows G D) c (fun w => vertices G c w C) h) := by
  intro n h
  have z : n ≤ h := by simpa [h] using (room_spec n 0).2.1
  have t : Fintype.card ↥D ≤ n*n := by
    rw [Fintype.card_coe]; exact (card_le_univ _).trans_eq (Fintype.card_prod V V)
  have v : Directed.budget n ≤ Weighted.bound n := by
    unfold Weighted.bound Directed.budget
    have := expansion n
    gcongr
  have m := (room_spec n 0).1
  exact run _ (fun w => vertex G c w C) alg (vertex_exact G D) hc z
    (t.trans (Nat.mul_le_mul z z)) z m le_rfl (fun _ nn => vertices_ok G C hc nn (v.trans m))
    (fun q => vertexCut_spec G D q hc C hn)

theorem edge_app [LinearOrder E] {s : LP E ↥D (V ⊕ E)} {c : E → ℚ} {a d : ℕ}
    (alg : ExactLP s a d) (hc : ∀ i, 0 ≤ c i) (C : ℕ) (hn : 1 ≤ Fintype.card V) :
    let n := Fintype.card V
    let h := room n (Fintype.card E)
    Guarantee n C h (objectiveSize c+2) a d (edgeFee h) (Edge.rows g D) c
      (call s (edgeRows g D) c (fun w => edges g c w C) h) := by
  intro n h
  obtain ⟨m,z,_⟩ := room_spec n (Fintype.card E)
  have lo : n ≤ h := (Nat.le_add_right ..).trans z
  have t : Fintype.card ↥D ≤ n*n := by
    rw [Fintype.card_coe]; exact (card_le_univ _).trans_eq (Fintype.card_prod V V)
  exact run _ (fun w => edge g c w C) alg (edge_exact g D) hc ((Nat.le_add_left ..).trans z)
    (t.trans (Nat.mul_le_mul lo lo)) ((Fintype.card_sum).le.trans z) m le_rfl
    (fun _ nn => edges_ok g C hc nn) (fun q => edgeCut_spec g D q hc C hn)
end Directed.Outer
