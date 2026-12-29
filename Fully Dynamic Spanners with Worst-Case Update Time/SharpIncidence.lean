import DynamicSpanners.Threshold
import DynamicSpanners.Spokes

namespace DynamicSpanners.Sharp
open Finset
variable {V : Type*} [LinearOrder V] [Fintype V]
instance (g : Graph V) (u v : V) : Decidable (Adj g u v) := by unfold Adj; infer_instance

/-- No loops and at most one arc per undirected edge. Only the input needs this. -/
def Simple (G : Graph V) : Prop := ∀ ⦃u v⦄, (u,v) ∈ G → (v,u) ∉ G

def restrictTo (G H : Graph V) := H.filter fun e => Adj G e.1 e.2

def Boundary (H : Graph V) := H.image Prod.fst ∪ H.image Prod.snd

def exposed (G H : Graph V) := G.filter fun e => e.1 ∈ Boundary H

def unpaid (G R : Graph V) := G.filter fun e => ¬ Adj R e.1 e.2

omit [Fintype V] in
theorem touches {G H : Graph V} {k : ℕ} {u v : V}
    (simple : Simple G) (m : (u,v) ∈ G) (path : Within H k u v) : u ∈ Boundary H := by
  obtain ⟨i,_,w⟩ := path
  cases w with
  | nil => exact False.elim (simple m m)
  | step adj _ =>
    rcases adj with a | a
    · exact mem_union.mpr (.inl (mem_image.mpr ⟨_,a,rfl⟩))
    · exact mem_union.mpr (.inr (mem_image.mpr ⟨_,a,rfl⟩))

theorem exposure {G : Graph V} (H : Graph V) {s : ℕ} (deg : Degree G s) :
    (exposed G H).card ≤ 2*s*H.card := by
  have cover : exposed G H ⊆ (Boundary H).biUnion (fun u => (out G u).image (u, ·)) := by
    rintro ⟨u,v⟩ m
    obtain ⟨e,b⟩ := mem_filter.mp m
    exact mem_biUnion.mpr ⟨u,b,mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,e⟩,rfl⟩⟩
  have bound : (Boundary H).card ≤ H.card + H.card :=
    (card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le)
  calc
    _ ≤ (Boundary H).card*s :=
      (card_le_card cover).trans (unionBound _ _ _ fun u _ => card_image_le.trans (deg u))
    _ ≤ (H.card+H.card)*s := Nat.mul_le_mul_right _ bound
    _ = _ := by ring

omit [Fintype V] in
theorem residual_charge {G : Graph V} (simple : Simple G) (R : Graph V) :
    G.card ≤ R.card + (unpaid G R).card := by
  let align := fun e : V × V => if e ∈ G then e else e.swap
  have cover : G ⊆ R.image align ∪ unpaid G R := by
    rintro ⟨u,v⟩ m
    by_cases h : Adj R u v
    · apply mem_union.mpr; left
      rcases h with a | a
      · exact mem_image.mpr ⟨(u,v),a,by simp [align,m]⟩
      · exact mem_image.mpr ⟨(v,u),a,by simp [align,simple m]⟩
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨m,h⟩))
  exact (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add
    card_image_le le_rfl))

theorem degree_size {R : Graph V} {d : ℕ} (cap : Degree R d) :
    R.card ≤ Fintype.card V * d := by
  have e : R = rows (out R) := by ext ⟨u,v⟩; simp [out]
  rw [e]
  exact rows_size cap

/-- One local output, with completely arbitrary orientation in R and H. -/
theorem one {G H R : Graph V} {k s d : ℕ}
    (simple : Simple G) (deg : Degree G s) (cap : Degree R d)
    (cover : ∀ ⦃u v⦄, Adj G u v → Adj R u v ∨ Within H k u v) :
    G.card ≤ Fintype.card V * d + 2*s*H.card := by
  have sub : unpaid G R ⊆ exposed G H := by
    rintro ⟨u,v⟩ m
    obtain ⟨a,b⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨a,touches simple a ((cover (.inl a)).resolve_left b)⟩
  exact (residual_charge simple R).trans
    (Nat.add_le_add (degree_size cap) ((card_le_card sub).trans (exposure H deg)))
end DynamicSpanners.Sharp
