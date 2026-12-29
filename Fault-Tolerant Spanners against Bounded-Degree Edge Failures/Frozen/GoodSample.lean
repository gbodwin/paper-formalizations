prelude
import LocalRouter
namespace LocalGraph
open JointCover Sample Fabric Grid Mixing
variable {n b k : Nat} {f : State n}

theorem edge_order {e : E n} (h : e ∈ graph f) :
    e.1.val < e.2.val ∧ f e = true := by
  simpa [graph] using h

theorem valence (f : State n) (x : V n) : load id (graph f) x = (adj f x).length := by
  let xs := (graph f).filter (MinDegree.star id x)
  let ys := (adj f x).map (key x)
  have hx : xs.Nodup := (simple f).filter _
  have hy : ys.Nodup := uniqMap (show (adj f x).Nodup from (row_nd _).filter _)
    (fun _ _ h => Classical.byContradiction fun he => inject he h)
  rw [← MinDegree.charge,← List.length_map (f := key x)]
  apply Nat.le_antisymm
  · apply hx.length_le_of_subset
    rintro ⟨u,v⟩ he
    obtain ⟨hh,hi⟩ := List.mem_filter.mp he
    obtain ⟨ho,hf⟩ := edge_order hh
    have ke : key u v = (u,v) := by
      have le : u.val ≤ v.val := Nat.le_of_lt ho
      simp [key,le]
    have ne : u ≠ v := by intro h; subst v; exact Nat.lt_irrefl _ ho
    have hm : v ∈ adj f u := (neighbors _ _ _).mpr ⟨Ne.symm ne,by rw [ke]; exact hf⟩
    simp [MinDegree.star] at hi
    rcases hi with rfl|rfl
    · exact List.mem_map.mpr ⟨_,hm,ke⟩
    · exact List.mem_map.mpr ⟨_,sym hm,(commute _ _).trans ke⟩
  · apply hy.length_le_of_subset
    intro e he
    obtain ⟨y,hy',rfl⟩ := List.mem_map.mp he
    refine List.mem_filter.mpr ⟨exists_edge hy',?_⟩
    rcases orient x y with h|h <;> simp [MinDegree.star,h]

theorem edges (h : Rich f b k) : (graph f).length ≤ n*width b k := by
  have e := supply_bound (vs := vs n) (virt := id) (links := graph f) (W := width b k)
    mem (fun x => by rw [valence]; exact h.few x)
  rwa [size] at e

theorem mass_bound (hk : 8*(n.log2+1)+2 ≤ k) :
    n^6*(n*n+n+n) ≤ 2^k := by
  have h : n ≤ n*n := by
    cases n with
    | zero => decide
    | succ n => exact Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
  calc
    _ ≤ n^6*(n*n*4) := Nat.mul_le_mul_left _ (by omega)
    _ = n^8*4 := by rw [← Nat.mul_assoc,← Nat.pow_two,← Nat.pow_add]
    _ ≤ 2^(bits n)*4 := Nat.mul_le_mul_right _ (Nat.le_of_lt (power _))
    _ ≤ _ := by rw [show 4=2^2 by decide,← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) hk

theorem high_probability {P : State n → Prop} (w : Window n b k) (hk : 8*(n.log2+1)+2 ≤ k)
    (h : ∀ f, Rich f b k → P f) : Lottery.safe (samples n b) P (n^6) := by
  have hn : 0 < n := by have := w.low; omega
  refine ⟨by rw [samples,Coins.size w.bp]; exact Nat.pow_pos w.bp,?_⟩
  have bound : count (samples n b) (fun f => ¬P f) ≤ count (samples n b) (fun f => ¬ Rich f b k) := by
    apply mono
    intro f _
    by_cases he : Rich f b k
    · simp [h _ he]
    · by_cases hp : P f <;> simp [hp,he]
  apply Nat.le_of_mul_le_mul_right (c := n*n+n+n) _ (by omega)
  rw [Nat.mul_assoc,Nat.mul_comm (samples _ _).length]
  exact Nat.le_trans (Nat.mul_le_mul bound (mass_bound hk)) (simultaneous w)

theorem lemma_B_1 (w : Window n b k) (hk : 8*(n.log2+1)+2 ≤ k) :
    Lottery.safe (samples n b) (fun f =>
      (∀ x, b*k ≤ load id (graph f) x ∧ load id (graph f) x ≤ width b k) ∧
      Universal f (width b k)) (n^6) := by
  apply high_probability w hk
  intro f h
  exact ⟨fun x => by rw [valence]; exact ⟨h.many x,h.few x⟩,all_demands w h⟩
end LocalGraph
