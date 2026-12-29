import VFTEmulators.FloodCalm
namespace VFTEmulators.Overflow
open Finset
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 800000
open Node
variable {c : Spec}
local notation "V" => Node c
local notation "D" => c.d
local notation "ff" => c.f
open VFTEmulators.Gadget (Coin legs mix draws agree bonus chooseFaults)

def nb (G : Graph V) (b : V) := univ.filter fun e => Adj G b e
theorem neighbors {G : Graph V} {b e : V} : e ∈ nb G b ↔ Adj G b e := by simp [nb]
def issue (R : Bag c) (P : Bag c) := (P.filter (opened R)).image fun q1 => q1.2.1
theorem bill (R P : Bag c) : (issue R P).card ≤ count R P := card_image_le
variable {R : Bag c} {b i j : Node c} {e : Sym2 (Node c)}
theorem earlier (h : s(b,i) ∈ prior R s(b,j)) : i ≠ j := by
  rintro rfl;exact lt_irrefl _ ((prior_mem R).mp h).2
theorem budget (o : Room c) (B : Finset V) (small : B.card ≤ 2*c.p)
    (first : ∀ i, s(b,i) ∈ prior R e → i ∈ B)
    (low : light R b B) : (nb (H R e) b).card ≤ ff := by
  have sub : nb (H R e) b ⊆ B ∪ issue R (short b B) ∪ issue R (long b B) := by
    intro a1 m
    rcases connected ((neighbors.mp m).2) with h|⟨i1,g1,h1,h2⟩|⟨i1,j1,g1,h1,h2,h3⟩
    · exact mem_union_left _ (mem_union_left _ (first _ h))
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨two b i1 a1,mem_filter.mpr
        ⟨shortIn (first _ h1) (old R h2).1,g1⟩,rfl⟩))
    exact mem_union_right _ (mem_image.mpr ⟨three b i1 j1 a1,mem_filter.mpr
      ⟨longIn (first _ h1) (old R h2).1 (old R h3).1,g1⟩,rfl⟩)
  apply (card_le_card sub).trans
  apply (card_union_le ..).trans
  apply le_trans (Nat.add_le_add ((card_union_le ..).trans
    (Nat.add_le_add small ((bill ..).trans low.1))) ((bill ..).trans low.2))
  rw [o.fval];omega
theorem finitePrice (b i : V) : 5*costW b i < ⊤ := by
  unfold costW price;split_ifs <;> finiteness
theorem isolate (size : (nb (H R s(b,i)) b).card ≤ ff) (ne : b ≠ i)
    (absent : s(b,i) ∉ H R s(b,i)) : Force R b i (nb (H R s(b,i)) b) := by
  refine ⟨size,fun h => (neighbors.mp h).1 rfl,fun h => absent (neighbors.mp h).2,?_⟩
  apply (finitePrice b i).trans_le
  apply le_dist
  intro a1 p
  cases p with
  | nil => exact (ne rfl).elim
  | cons _ g rest => exact (rest.start (neighbors.mpr g)).elim

theorem noDirect (o : Room c) (B : Finset V) (small : B.card ≤ 2*c.p)
    (first : ∀ j, s(b,j) ∈ prior R s(b,i) → j ∈ B)
    (low : light R b B) (ne : b ≠ i)
    (twoBad : ∀ j ∈ B, 0 < tag j i → ¬ opened R (two b j i))
    (threeBad : ∀ j ∈ B, ∀ m, 0 < tag j m → 0 < tag m i → ¬ opened R (three b j m i)) :
    Force R b i (nb (H R s(b,i)) b) := by
  apply isolate (budget o B small first low) ne
  intro h
  rcases connected h with g|⟨n,l,g,k⟩|⟨n,m,l,g,k,p⟩
  · exact earlier g rfl
  · exact twoBad n (first n g) (old R k).1 l
  exact threeBad n (first n g) m (old R k).1 (old R p).1 l

end
end VFTEmulators.Overflow
