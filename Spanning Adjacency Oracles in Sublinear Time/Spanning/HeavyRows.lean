import Spanning.MultiMiss

namespace Spanning
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : Graph V}
variable {M k j D r : ℕ}

def RowHit (S : (V × V) → V → Finset V) (D r : ℕ) (w : V → Finset V) :=
  ∀ p, D ≤ r*massRows (S p) → ∃ v, ¬ Disjoint (w v) (S p v)

open Classical in
noncomputable def rowFailures (G : Graph V) (S : (V × V) → V → Finset V) (D r k : ℕ) :=
  (pool G k).filter fun w => ¬ RowHit S D r w

theorem row_cover (S : (V × V) → V → Finset V)
    (sub : ∀ p v, S p v ⊆ nb G v)
    (cap : ∀ p v, (S p v).Nonempty → (nb G v).card ≤ M)
    (mp : 0 < M) (jp : 0 < j)
    (enough : ∀ m : ℕ, D ≤ r*m → M*j ≤ m*k) :
    2^j * (rowFailures G S D r k).card ≤ (Fintype.card V)^2 * (pool G k).card := by
  classical
  let I := (univ : Finset (V × V)).filter fun p => D ≤ r*massRows (S p)
  let events := fun p => emptyRows G (S p) k
  have bad : rowFailures G S D r k ⊆ I.biUnion events := by
    intro w h
    obtain ⟨hw,miss⟩ := mem_filter.mp h
    unfold RowHit at miss
    push Not at miss
    obtain ⟨p,b,no⟩ := miss
    refine mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,b⟩,Fintype.mem_piFinset.mpr ?_⟩
    exact fun v => mem_filter.mpr ⟨Fintype.mem_piFinset.mp hw v,no v⟩
  have per : ∀ p ∈ I, 2^j * (events p).card ≤ (pool G k).card :=
    fun p h => rows_miss (S p) (sub p) (cap p) mp jp (enough _ (mem_filter.mp h).2)
  have size : I.card ≤ (Fintype.card V)^2 := by
    simpa only [Fintype.card_prod,pow_two] using card_le_univ I
  exact (Nat.mul_le_mul_left _ (card_le_card bad)).trans
    ((finite_union I events per).trans (Nat.mul_le_mul_right _ size))

def fromRows (S : V → Finset V) :=
  univ.biUnion fun v => (S v).image fun x => (v,x)

theorem row_size (S : V → Finset V) : (fromRows S).card ≤ massRows S :=
  card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)

theorem row_mem {S : V → Finset V} {x y : V} (h : y ∈ S x) : (x,y) ∈ fromRows S :=
  mem_biUnion.mpr ⟨x,mem_univ _,mem_image.mpr ⟨y,h,rfl⟩⟩

def thinRows (S : (V × V) → V → Finset V) (A : Finset (V × V)) (D r : ℕ) :=
  (A.filter fun p => r*massRows (S p) < D).biUnion fun p => fromRows (S p)

theorem row_limit (S : (V × V) → V → Finset V) (A : Finset (V × V)) (D r : ℕ) :
    r*(thinRows S A D r).card ≤ A.card*D := by
  unfold thinRows
  apply le_trans _ (Nat.mul_le_mul_right _ (card_le_card (filter_subset (fun p => r*massRows (S p) < D) A)))
  apply finite_union
  exact fun p h => (Nat.mul_le_mul_left _ (row_size (S p))).trans (mem_filter.mp h).2.le

end Spanning
