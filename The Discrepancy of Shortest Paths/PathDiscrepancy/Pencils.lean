import PathDiscrepancy.PrimitiveCount
import PathDiscrepancy.RichRay
import PathDiscrepancy.SquareSpan

namespace PathDiscrepancy.Square
open Finset
variable {p : Site} {N L H r : ℕ} {l : Tag}

def pool (N L H r : ℕ) :=
  ((band L H).biUnion fun d => (univ : Finset Bool).biUnion fun s =>
    (sites N).image (line N d s)).filter (fun l => r ≤ (row N l).card)

theorem bounds {d : Site} (m : d ∈ band L H) :
    (0 < d.1 ∧ d.1 ≤ H) ∧ (0 < d.2 ∧ d.2 ≤ H) ∧
    d.1.Coprime d.2 ∧ L < max d.1 d.2 := by
  obtain ⟨a,b⟩ := mem_sdiff.mp m
  obtain ⟨e,f⟩ := mem_filter.mp a
  simp only [box,mem_product,mem_Icc] at e b
  exact ⟨e.1,e.2,f,by omega⟩

theorem data (m : l ∈ pool N L H r) :
    l.1 ∈ band L H ∧ r ≤ (row N l).card := by
  obtain ⟨t,h⟩ := mem_filter.mp m
  obtain ⟨d,i,b⟩ := mem_biUnion.mp t
  obtain ⟨s,_,z⟩ := mem_biUnion.mp b
  obtain ⟨p,_,rfl⟩ := mem_image.mp z
  exact ⟨i,h⟩

def pencil (N : ℕ) (P : Finset Tag) (p : Site) := P.filter fun l => p ∈ row N l

theorem many (hp : p ∈ sites N) (room : 2*H*(r-1) < N) :
    (band L H).card ≤ (pencil N (pool N L H r) p).card := by
  have sub : band L H ⊆ (pencil N (pool N L H r) p).image Prod.fst := by
    intro d m
    obtain ⟨⟨a,x⟩,⟨_,y⟩,_⟩ := bounds m
    obtain ⟨s,e⟩ := rich hp a x y room
    refine mem_image.mpr ⟨line N d s p,mem_filter.mpr ⟨mem_filter.mpr ⟨?_,e⟩,
      in_row.mpr ⟨hp,rfl⟩⟩,rfl⟩
    exact mem_biUnion.mpr ⟨d,m,mem_biUnion.mpr ⟨s,mem_univ _,mem_image_of_mem _ hp⟩⟩
  exact (card_le_card sub).trans card_image_le

theorem few (p : Site) : (pencil N (pool N L H r) p).card ≤ H^2*2 := by
  let f := fun l : Tag => (l.1,l.2.1)
  have b : (pencil N (pool N L H r) p).card ≤ ((box H) ×ˢ (univ : Finset Bool)).card := by
    apply card_le_card_of_injOn f
    · intro i m
      exact mem_product.mpr ⟨(mem_filter.mp (mem_sdiff.mp
        (data (mem_filter.mp m).1).1).1).1,mem_univ _⟩
    intro i mi j mj e
    have a := (in_row.mp (mem_filter.mp mi).2).2
    have b := (in_row.mp (mem_filter.mp mj).2).2
    obtain ⟨u,v⟩ := Prod.mk.inj e
    rw [u,v] at a
    exact Prod.ext u (Prod.ext v (a.symm.trans b))
  simpa only [card_product,count,card_univ,Fintype.card_bool] using b

theorem double_count (N : ℕ) (P : Finset Tag) :
    (∑ l ∈ P, (row N l).card) = ∑ p ∈ sites N, (pencil N P p).card := by
  have e (l : Tag) : (row N l).card = ∑ p ∈ sites N, if p ∈ row N l then 1 else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (show row N l ⊆ sites N from filter_subset _ _)]
    simp
  simp only [e]
  rw [sum_comm]
  exact sum_congr rfl fun p _ => by rw [← sum_filter]; simp [pencil]

end PathDiscrepancy.Square
