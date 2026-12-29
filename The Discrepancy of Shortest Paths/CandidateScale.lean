import CandidateMetric
import PathDiscrepancy.LadderRate

namespace PathDiscrepancy.Ladder.Candidate
open Finset
variable {n k : ℕ} {F : Finset (Finset ℕ)}

def scatter (k : ℕ) (X : Finset ℕ) := X.image (fun i => i*k)
def rows (k : ℕ) (F : Finset (Finset ℕ)) := F.image (scatter k)
def fits (n : ℕ) (F : Finset (Finset ℕ)) := ∀ X ∈ F, X ⊆ range n

theorem inside {X : Finset ℕ} (h : X ⊆ range n) :
    scatter k X ⊆ range (n*k+1) := by
  intro j hj
  obtain ⟨i,m,rfl⟩ := mem_image.mp hj
  exact mem_range.mpr (Nat.lt_succ_of_le (Nat.mul_le_mul_right _ (mem_range.mp (h m)).le))

theorem transfer {d : ℤ} (hk : 0 < k) (ok : fits n F) (low : hard n F d) :
    hard (n*k+1) (rows k F) d := by
  intro c
  obtain ⟨X,hx,lb⟩ := low (fun j => c (j*k))
  refine ⟨_,mem_image_of_mem _ hx,?_⟩
  rw [linearAnswer_eq,inter_eq_right.mpr (inside (k := k) (ok X hx)),scatter,
    sum_image (fun i _ j _ h => Nat.eq_of_mul_eq_mul_right hk h)]
  rw [linearAnswer_eq,inter_eq_right.mpr (ok X hx)] at lb
  exact lb

theorem switches {X : Finset ℕ} (hn : 0 < n) (h : X ⊆ range n) :
    (scatter k X).card + endCol (scatter k X) ≤ n := by
  have b : (scatter k X).card ≤ X.card := card_image_le
  unfold endCol
  split
  · exact b.trans ((card_le_card h).trans_eq (card_range _))
  rename_i miss
  have absent : 0 ∉ X := fun m => miss (mem_image.mpr ⟨0,m,Nat.zero_mul _⟩)
  have g : insert 0 X ⊆ range n := insert_subset (mem_range.mpr hn) h
  have t := card_le_card g
  rw [card_insert_of_notMem absent,card_range] at t
  exact Nat.succ_le_succ (show (scatter k X).card ≤ X.card from b) |>.trans t

def approx {α : Type*} [DecidableEq α] (U : Finset α) (R : α → α → Prop)
    (k : ℕ) (p : List α) : Prop :=
  ∀ q : List α, q.toFinset ⊆ U → q.IsChain R → q.head? = p.head? →
    q.getLast? = p.getLast? → k * hops p ≤ (k+1) * hops q

theorem stretch {X : Finset ℕ} (hn : 0 < n) (hk : 0 < k) (h : X ⊆ range n)
    (s : Bool) :
    let p := path (scatter k X) s (n*k+1)
    approx (verts (n*k+1)) grid k p ∧
      approx (keys (n*k+1)) line k (Edges.edges p) := by
  let Y := scatter k X
  let p := path Y s (n*k+1)
  have len : p.length = n*k+1 + Y.card := by
    rw [show p = path Y s (n*k+1) from rfl,size_path,inter_eq_right.mpr (inside h)]
  have b : Y.card + endCol Y ≤ n := switches hn h
  have pos := Nat.mul_pos hn hk
  have full : k * Y.card ≤ n*k := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_right k (by omega)
  constructor
  · intro q _ chain first last
    have a : q.head?.map Prod.fst = some (n*k) := by
      obtain ⟨t,e⟩ := head Y s (n*k)
      rw [first,show scatter k X = Y from rfl,e]
      rfl
    have z : q.getLast?.map Prod.fst = some 0 := by rw [last]; exact last_grid _ _ _
    have lo := span _ q chain (fun x _ y _ adj => by unfold grid at adj; omega) a z
    change k * hops p ≤ _
    rw [hops,len,Nat.succ_mul]
    have t := Nat.mul_le_mul_left k (show n*k ≤ hops q by omega)
    rw [show n*k+1+Y.card-1 = n*k+Y.card by omega,Nat.mul_add]
    omega
  intro q sub chain first last
  obtain ⟨m,eq⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have a : q.head?.map high = some (n*k) := by rw [first,eq]; exact first_line _ _ _
  have z : q.getLast?.map high = some (endCol Y) := by rw [last,eq]; exact last_line _ _ _
  have lo := span _ q chain (fun x u y v => line_step (sub (List.mem_toFinset.mpr u))
    (sub (List.mem_toFinset.mpr v))) a z
  change k * hops (Edges.edges p) ≤ _
  rw [hops,edge_len,hops,len,Nat.succ_mul]
  have t := Nat.mul_le_mul_left k lo
  rw [Nat.mul_add] at t
  have j := Nat.mul_le_mul_left k b
  rw [Nat.mul_add,Nat.mul_comm k n] at j
  have g : endCol Y ≤ 1 := by unfold endCol; split <;> decide
  have diff := Nat.mul_le_mul_left k (show n*k+1+Y.card-1-1 + 1 = n*k + Y.card by omega).le
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_add] at diff
  by_cases empty : endCol Y = 0
  · rw [empty,Nat.mul_zero] at t
    omega
  have one : endCol Y = 1 := by omega
  rw [one,Nat.mul_one] at j t
  omega

end PathDiscrepancy.Ladder.Candidate
