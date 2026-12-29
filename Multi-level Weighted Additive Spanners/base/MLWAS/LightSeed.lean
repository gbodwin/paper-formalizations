import MLWAS.CubeFive
namespace MLWAS.Continuous.Pack
open Finset
noncomputable section
open scoped Classical
open Repair (bits hubBits)
variable {V : Type} {G : Continuous.Graph V} {H F K : Edges V} {x y z : V}
  {S : Finset V} {d t i j : ℝ} {a b k c N : ℕ} {D : Trip G}

def Light (G : Graph V) (H : Edges V) (a : ℕ) :=
  ∀ u v, s(u,v) ∈ G.E → s(u,v) ∉ H →
    ∃ A : Finset V, A.card = a ∧ ∀ z ∈ A, s(u,z) ∈ H ∧ G.w s(u,z) ≤ G.w s(u,v)

theorem cheapest (S : Finset V) (f : V → ℝ) (a : ℕ) :
    ∃ A ⊆ S, A.card ≤ a ∧ ∀ v ∈ S, v ∉ A →
      A.card = a ∧ ∀ z ∈ A, f z ≤ f v := by
  by_cases h : a ≤ S.card
  · obtain ⟨B,sub,sz⟩ := exists_subset_card_eq h
    obtain ⟨A,m,low⟩ := exists_min_image (S.powersetCard a)
      (fun T => ∑ u ∈ T, f u) ⟨B,mem_powersetCard.mpr ⟨sub,sz⟩⟩
    obtain ⟨ss,eq⟩ := mem_powersetCard.mp m
    refine ⟨A,ss,eq.le,fun v hv nv => ⟨eq,?_⟩⟩
    intro z hz
    have ne : v ∉ A.erase z := fun p => nv (mem_of_mem_erase p)
    have small := low (insert v (A.erase z)) (mem_powersetCard.mpr
      ⟨insert_subset hv ((erase_subset ..).trans ss),by
        rw [card_insert_of_notMem ne,card_erase_of_mem hz]
        have := card_pos.mpr ⟨_,hz⟩
        omega⟩)
    rw [sum_insert ne] at small
    linarith [add_sum_erase A f hz]
  exact ⟨S,Subset.rfl,le_of_not_ge h,fun _ v n => (n v).elim⟩

variable [Fintype V]

def near (G : Graph V) (x : V) := univ.filter fun y => s(x,y) ∈ G.E
def selected (G : Graph V) (a : ℕ) (x : V) :=
  (cheapest (near G x) (fun z => G.w s(x,z)) a).choose
def seed (G : Graph V) (a : ℕ) :=
  univ.biUnion fun x => (selected G a x).image fun y => s(x,y)

theorem seed_sub (G : Graph V) (a : ℕ) : seed G a ⊆ G.E := by
  intro e he
  obtain ⟨x,_,m⟩ := mem_biUnion.mp he
  obtain ⟨y,h,rfl⟩ := mem_image.mp m
  exact (mem_filter.mp ((cheapest (near G x) (fun z => G.w s(x,z)) a).choose_spec.1 h)).2

theorem seed_card (G : Graph V) (a : ℕ) : (seed G a).card ≤ Fintype.card V * a := by
  apply card_biUnion_le.trans
  simpa using sum_le_card_nsmul univ
    (fun x => ((selected G a x).image fun y => s(x,y)).card) a
    (fun x _ => card_image_le.trans (cheapest (near G x) (fun z => G.w s(x,z)) a).choose_spec.2.1)

theorem seed_light (G : Graph V) (a : ℕ) : Light G (seed G a) a := by
  intro x y e h
  have inc : ∀ z ∈ selected G a x, s(x,z) ∈ seed G a :=
    fun z hz => mem_biUnion.mpr ⟨x,mem_univ _,mem_image_of_mem _ hz⟩
  obtain ⟨l,le⟩ := (cheapest (near G x) (fun z => G.w s(x,z)) a).choose_spec.2.2 y
    (mem_filter.mpr ⟨mem_univ _,e⟩) (fun m => h (inc _ m))
  exact ⟨_,l,fun z m => ⟨inc z m,le z m⟩⟩

end
end MLWAS.Continuous.Pack

