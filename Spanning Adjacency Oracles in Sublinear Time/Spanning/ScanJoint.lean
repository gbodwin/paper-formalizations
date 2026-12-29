import Spanning.ScanDelay

namespace Spanning.Scan
open Color Multi Finset
variable {n l j r : ℕ} {G : Graph (Vertex n)} {o : Rows n} {w : Vertex n → ℕ}

def load (G : Graph (Vertex n)) (o : Rows n) (l j : ℕ) (w : Vertex n → ℕ) :=
  if volume G ≤ n*l^2 then centerReads G l j w
  else ∑ v, (probeRows o l j w v).2

def timely (G : Graph (Vertex n)) (l j x : ℕ) :=
  if volume G ≤ n*l^2 then l*x ≤ (Nat.clog 2 n+1)*(16*j*volume G+4*j*l*n)
  else x ≤ n*l

theorem assigned_cost (jp : 0 < j) (hw : w ∈ colors n l) (ok : w ∉ slow G o l j) :
    timely G l j (load G o l j w) := by
  unfold slow at ok
  unfold timely load
  split <;> rename_i t
  · rw [ite_eq_left t] at ok
    exact center_reads jp hw ok
  · rw [ite_eq_right t] at ok
    exact row_reads hw ok

def Efficient (G : Graph (Vertex n)) (m : Mode) (a : Axis G (base m n) → Rows n)
    (u : Axis G (base m n) → Choices n) :=
  let j := 100*Nat.clog 2 n
  ∀ i, timely G (ellAt G (base m n) i) j (load G (a i) (ellAt G (base m n) i) j (u i).1)

open Classical in
theorem efficient_orders (G : Graph (Vertex n)) (hn : 2 ≤ n) (m : Mode) (r : ℕ) :
    n^95*((tapes G m r).filter (fun z => ¬Efficient G m z.1 z.2)).card ≤ (tapes G m r).card := by
  let b := base m n
  let j := 100*Nat.clog 2 n
  let E := orders G b
  let F := productSpace G (ellAt G b) r j
  let Y := fun a => delays G b a r j
  have jp : 0 < j := Nat.mul_pos (by decide) (Nat.clog_pos (by decide) hn)
  have t : n^95 * (trials_bad E F ∅ Y).card ≤ (0+1) * (E ×ˢ F).card := by
    apply trials_bound (by simp)
    intro a he
    rw [one_mul]
    exact delay_tail hn (base_spec m hn).1 he r
  rw [zero_add,one_mul] at t
  apply le_trans _ t
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro z he
  obtain ⟨leg,no⟩ := mem_filter.mp he
  by_contra out
  have good : z.2 ∉ Y z.1 := (trials_safe leg out).2
  have u : z.2 ∈ F := (mem_product.mp leg).2
  apply no
  intro i
  exact assigned_cost jp (mem_product.mp (Fintype.mem_piFinset.mp u i)).1
    (no_delay u good i)

open Classical in
theorem assignments_joint (s : Simple G) (hn : 2 ≤ n) (m : Mode) (r : ℕ) :
    n^94*((tapes G m r).filter fun z =>
      ¬(property G hn m r (answerAt G hn m r z.1 z.2) ∧ Efficient G m z.1 z.2)).card ≤
      (tapes G m r).card := by
  classical
  let E := tapes G m r
  let B := E.filter fun z => ¬Efficient G m z.1 z.2
  have count : n^95 * (errors G hn m r ∪ B).card ≤ 2*E.card := by
    apply (Nat.mul_le_mul_left _ (card_union_le ..)).trans
    rw [Nat.mul_add,two_mul]
    exact Nat.add_le_add (random_orders s hn m r).2 (efficient_orders G hn m r)
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < n)
  apply le_trans _ (count.trans (Nat.mul_le_mul_right _ hn))
  rw [← Nat.mul_assoc,← pow_succ']
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro z hz
  obtain ⟨leg,bad⟩ := mem_filter.mp hz
  by_cases ok : Efficient G m z.1 z.2
  · exact mem_union_left _ (mem_filter.mpr ⟨leg,fun t => bad ⟨t,ok⟩⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨leg,ok⟩)

end Spanning.Scan
