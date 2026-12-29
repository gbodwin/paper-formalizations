import Spanning.RankCharged
import Spanning.WorkTotal

namespace Spanning.Stage
open Finset Multi Scan Color Shuffle
variable {n l j r : ℕ} {I : Input n} {m : Mode} {z : Choices n} {o : Rows n}

abbrev OrderTape (n : ℕ) := Vertex n → List ℕ
abbrev Data (n : ℕ) := OrderTape n × Prepare.Tape n

def domain (I : Input n) (l : ℕ) := allTapes I ×ˢ Prepare.domain I l

def plan (I : Input n) (r j : ℕ) (p : Prepare.Tape n) : Choices n :=
  (p.1,batch I (2*r*j) p.2)

noncomputable def orders (I : Input n) (l : ℕ) (a : OrderTape n) : Rows n :=
  if volume I.graph ≤ n*l^2 then fun _ => univ.toList else fun v => listing I v (a v)

theorem valid_order {a : OrderTape n} (h : a ∈ allTapes I) (l : ℕ) (v : Vertex n) :
    orders I l a v ∈ sequenceAt I.graph l v := by
  rw [orders,sequenceAt]
  split
  · exact mem_singleton_self _
  · rw [← (exact_orders I v).1]
    exact mem_image_of_mem _ (Fintype.mem_piFinset.mp h v)

theorem order_full (a : ∀ v, o v ∈ sequenceAt I.graph l v) : Full I.graph o := by
  intro v x e
  have b := a v
  rw [sequenceAt] at b
  split at b
  · rw [mem_singleton.mp b]; simp
  · exact (List.perm_of_mem_permutations (List.mem_toFinset.mp b)).mem_iff.mpr
      (mem_toList.mpr (mem_filter.mpr ⟨mem_univ _,e⟩))

theorem order_low (a : ∀ v, o v ∈ sequenceAt I.graph l v) (b : ¬volume I.graph ≤ n*l^2) :
    Shuffled I.graph o := by
  intro v
  have t := a v
  rw [sequenceAt,ite_eq_right b] at t
  exact List.perm_of_mem_permutations (List.mem_toFinset.mp t)

theorem plan_law (I : Input n) (l r j : ℕ) :
    EvenMap (Prepare.domain I l) (space I.graph l r j) (plan I r j)
      (∏ v, Shuffle.factor (I.degree v) (2*r*j)) :=
  (uniform_batch I (2*r*j)).add_left _

def Clear (G : Graph (Vertex n)) (o : Rows n) (m : Mode) (l r j : ℕ) (z : Choices n) :=
  z ∉ Scan.reject G o m l r j ∧ z.1 ∉ slow G o l j

open Classical in
theorem clear_bound (hn : 2 ≤ n) (lp : 0 < l) (m : Mode) (r : ℕ)
    (a : ∀ v, o v ∈ sequenceAt I.graph l v) :
    let j := 100*Nat.clog 2 n
    let E := space I.graph l r j
    n^95*(E.filter fun z => ¬Clear I.graph o m l r j z).card ≤ E.card := by
  intro j E
  have jp : 0 < j := Nat.mul_pos (by decide) (Nat.clog_pos (by decide) hn)
  let A := Scan.reject I.graph o m l r j
  let B := slow I.graph o l j ×ˢ pool I.graph (2*r*j)
  have t : (E.filter fun z => ¬Clear I.graph o m l r j z) ⊆ A ∪ B := by
    intro z hz
    obtain ⟨leg,fail⟩ := mem_filter.mp hz
    by_cases e : z ∈ A
    · exact mem_union_left _ e
    · exact mem_union_right _ (mem_product.mpr
        ⟨Classical.byContradiction (fun h => fail ⟨e,h⟩),(mem_product.mp leg).2⟩)
  apply high_confidence hn (q := 2) (Nat.succ_le_succ (Nat.clog_pos (by decide) hn))
  apply le_trans (Nat.mul_le_mul_left _ ((card_le_card t).trans (card_union_le ..)))
  rw [Nat.mul_add,two_mul]
  exact Nat.add_le_add (scan_bound I.graph o m lp jp r) (slow_bound lp jp (order_low a))

end Spanning.Stage
