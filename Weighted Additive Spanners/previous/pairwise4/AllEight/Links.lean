import AllEight.Scale
open Finset
namespace WA.Exec.Eight
variable {V : Type} [LinearOrder V] [Fintype V]
local notation "n" => Fintype.card V

/-- On a hit choose one cheapest root neighbor, breaking ties by vertex order. -/
def near (N : Network V) (R : Finset V) (x : V) :=
  pick (fun y => N.w s(x,y)) (R ∩ Two.adj N x) 1

def links (N : Network V) (R : Finset V) : Ed V :=
  univ.biUnion fun x => (near N R x).image fun y => s(x,y)

theorem near_spec (N : Network V) (R : Finset V) (x : V) :
    near N R x ⊆ R ∩ Two.adj N x ∧ #(near N R x) ≤ 1 ∧
    ∀ y ∈ R ∩ Two.adj N x, ∃ z ∈ near N R x, N.w s(x,z) ≤ N.w s(x,y) := by
  obtain ⟨sub,sz,best⟩ := pick_spec (fun y => N.w s(x,y)) (R ∩ Two.adj N x) 1
  refine ⟨sub,sz,?_⟩
  intro y hy
  by_cases h : y ∈ near N R x
  · exact ⟨y,h,le_rfl⟩
  obtain ⟨eq,le⟩ := best y hy h
  obtain ⟨z,hz⟩ := card_pos.mp (eq.symm ▸ (show 0 < 1 by decide))
  exact ⟨z,hz,le z hz⟩

theorem link_spec (N : Network V) (R : Finset V) :
    links N R ⊆ N.E ∧ #(links N R) ≤ n ∧
    ∀ u v, s(u,v) ∈ N.E → s(u,v) ∉ Two.stars N R → ∃ r ∈ R, s(u,r) ∈ links N R := by
  refine ⟨?_,card_biUnion_le.trans ?_,?_⟩
  · intro e he
    obtain ⟨x,_,ht⟩ := mem_biUnion.mp he
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
    exact (mem_filter.mp (mem_inter.mp ((near_spec N R x).1 hy)).2).2
  · simpa using sum_le_sum (s := (univ : Finset V))
      (fun x _ => (card_image_le (s := near N R x) (f := fun y => s(x,y))).trans
        (near_spec N R x).2.1)
  intro u v e ne
  rw [Two.stars_eq] at ne
  obtain ⟨y,hy,ey⟩ := star_hit (G := N.real) e ne
  obtain ⟨r,hr,_⟩ := (near_spec N R u).2.2 y
    (mem_inter.mpr ⟨hy,mem_filter.mpr ⟨mem_univ _,ey⟩⟩)
  exact ⟨r,(mem_inter.mp ((near_spec N R u).1 hr)).1,
    mem_biUnion.mpr ⟨u,mem_univ _,mem_image_of_mem _ hr⟩⟩

def trial (N : Network V) (R : Finset V) : Ed V :=
  Two.stars N R ∪ links N R ∪ (Exec.solve N R).graph

/-- The purchased subset graph lives on the original input. Only after
its scan do the missed stars and chosen links join the result. -/
theorem trial_spec (N : Network V) (R : Finset V) :
    Spans N.real (trial N R) univ (8*N.real.W) := by
  obtain ⟨sub,_,lk⟩ := link_spec N R
  obtain ⟨sp,_⟩ := subset6 N R
  have stars : Two.stars N R ⊆ N.E := by rw [Two.stars_eq]; exact star_sub N.real R
  have incl : trial N R ⊆ N.E := union_subset (union_subset stars sub) sp.1
  refine ⟨incl,?_⟩
  rintro ⟨x,y⟩ _ reach
  obtain ⟨_,_,_,p⟩ := geodesic (trial N R) (G := N.real) (x := x) (y := y) reach
  refine endsBridge (R := R) ?_ ⟨incl,fun i hi hr => ((sp.2 i hi hr).mono subset_union_right)⟩ p
  intro u v e ne
  obtain ⟨r,hr,er⟩ := lk u v e (fun h => ne (mem_union_left _ (mem_union_left _ h)))
  exact ⟨r,hr,mem_union_left _ (mem_union_right _ er)⟩

theorem split_size (N : Network V) (R : Finset V) :
    #(trial N R) ≤ #(Two.stars N R) + n + #((Exec.solve N R).graph) :=
  (card_union_le ..).trans (Nat.add_le_add
    ((card_union_le ..).trans (Nat.add_le_add le_rfl (link_spec N R).2.1)) le_rfl)

end WA.Exec.Eight
