import Spanning.ScanFamily
import Spanning.Perms

namespace Spanning.Scan
open Finset Color Multi
variable {n : ℕ} {G : Graph (Vertex n)}

def shortcut (G : Graph (Vertex n)) (m : Mode) : Prop := m = .three ∧ early G

open Classical in
noncomputable def answerAt (G : Graph (Vertex n)) (hn : 2 ≤ n) (m : Mode) (r : ℕ)
    (o : Axis G (base m n) → Rows n) (u : Axis G (base m n) → Choices n) :=
  if shortcut G m then G else
  graphAt G o m (ellAt G (base m n)) (delta G hn (base m n)) r (100*Nat.clog 2 n) u

def property (G : Graph (Vertex n)) (hn : 2 ≤ n) (m : Mode) (r : ℕ) (H : Graph (Vertex n)) :=
  let b := base m n
  let δ := delta G hn b
  Spanner G H m.stretch ∧
    r*power m δ*H.card ≤ totalBudget m n δ r (100*Nat.clog 2 n) (Nat.clog 2 n+1)

theorem pass (G : Graph (Vertex n)) (hn : 2 ≤ n) (m : Mode) (r : ℕ)
    (o : Axis G (base m n) → Rows n) (u : Axis G (base m n) → Choices n)
    (ok : works G o m (ellAt G (base m n)) (delta G hn (base m n)) r (100*Nat.clog 2 n) u) :
    property G hn m r (answerAt G hn m r o u) := by
  unfold answerAt
  split
  · rename_i h
    obtain ⟨rfl,e⟩ := h
    have t := return_all hn e r
    exact ⟨t.1,t.2.trans (Nat.le_add_right ..)⟩
  · exact ⟨ok.1,ok.2.trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (axis_count G _)) _)⟩

noncomputable def tapes (G : Graph (Vertex n)) (m : Mode) (r : ℕ) :=
  let b := base m n
  orders G b ×ˢ productSpace G (ellAt G b) r (100*Nat.clog 2 n)

open Classical in
noncomputable def errors (G : Graph (Vertex n)) (hn : 2 ≤ n) (m : Mode) (r : ℕ) :=
  (tapes G m r).filter fun z => ¬property G hn m r (answerAt G hn m r z.1 z.2)

/-- Printed Lemmas 4.4 and 5.6, with the simultaneous stretch event.
Tapes for a skipped branch are independent unused randomness. -/
theorem random_orders (s : Simple G) (hn : 2 ≤ n) (m : Mode) (r : ℕ) :
    (tapes G m r).Nonempty ∧ n^95*(errors G hn m r).card ≤ (tapes G m r).card := by
  classical
  let b := base m n
  let ell := ellAt G b
  let j := 100*Nat.clog 2 n
  let E := orders G b
  let F := productSpace G ell r j
  let Y := fun o => exceptionAt G o m ell (delta G hn b) r j
  refine ⟨(orders_live G b).product (product_live G (positive (base_spec m hn).1) r j),?_⟩
  have h : n^95 * (trials_bad E F ∅ Y).card ≤ (0+1) * (E ×ˢ F).card := by
    apply trials_bound (by simp)
    intro o he
    rw [one_mul]
    exact (ordered s hn m r o (orders_full he)).2.2
  rw [zero_add,one_mul] at h
  apply le_trans _ h
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro z he
  obtain ⟨leg,no⟩ := mem_filter.mp he
  by_contra out
  have hh : z.2 ∉ Y z.1 := (trials_safe leg out).2
  have a : works G z.1 m ell (delta G hn b) r j z.2 :=
    Classical.byContradiction fun neg => hh (mem_filter.mpr ⟨(mem_product.mp leg).2,neg⟩)
  exact no (pass G hn m r z.1 z.2 a)

end Spanning.Scan
