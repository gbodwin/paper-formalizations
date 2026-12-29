import DynamicSpanners.Cluster

namespace DynamicSpanners.Outgoing
open Finset
variable {V : Type*} [LinearOrder V] [Fintype V]

def color (G : Graph V) (S : Finset V) (x : V) := first 1 (out G x ∩ S)
def bucket (G : Graph V) (S : Finset V) (p : V × V) :=
  G.filter fun e => p.1 ∈ color G S e.1 ∧ e.2 = p.2

/-- Give the proposal the benefit of representatives even for free heads. -/
def emit (G : Graph V) (S : Finset V) :=
  rows (color G S) ∪ (S ×ˢ univ).biUnion fun p => pick (bucket G S p)

theorem emitted {G : Graph V} {S : Finset V} {x y : V} (h : (x,y) ∈ emit G S) :
    (x,y) ∈ G ∧ (color G S x).Nonempty := by
  rcases mem_union.mp h with a|b
  · have z : y ∈ color G S x := mem_rows.mp a
    exact ⟨(mem_filter.mp (mem_inter.mp (first_sub _ _ z)).1).2, y, z⟩
  obtain ⟨p,_,e⟩ := mem_biUnion.mp b
  obtain ⟨g,m,_⟩ := mem_filter.mp (pick_sub _ e)
  exact ⟨g,p.1,m⟩

def pay (d : ℕ) (G : Graph V) := rows fun x => first d (out G x)

theorem repaired (G : Graph V) (S : Finset V) (d : ℕ)
    (hit : ∀ x, d < (out G x).card → (out G x ∩ S).Nonempty) :
    let H := emit G S
    let R := pay d G
    Sub H G ∧ Sub R G ∧ Degree R d ∧ H.card ≤ Fintype.card V + S.card * Fintype.card V ∧
      ∀ ⦃x y⦄, Adj G x y → Adj R x y ∨ Within H 3 x y := by
  intro H R
  have spoke {x c : V} (h : c ∈ color G S x) : Adj H x c :=
    .inl (mem_union_left _ (mem_rows.mpr h))
  have one {x y : V} (m : (x,y) ∈ G) : Adj R x y ∨ Within H 3 x y := by
    by_cases t : (out G x).card ≤ d
    · exact .inl (.inl (mem_rows.mpr (by rw [first_all t];simp [out,m])))
    have l : (color G S x).Nonempty := by
      rw [←card_pos,color,first_size]
      exact lt_min (by decide) (card_pos.mpr (hit x (by omega)))
    obtain ⟨c,a⟩ := l
    have cs := (mem_inter.mp (first_sub _ _ a)).2
    obtain ⟨⟨u,v⟩,z⟩ := picked (show (bucket G S (c,y)).Nonempty from
      ⟨(x,y),mem_filter.mpr ⟨m,a,rfl⟩⟩)
    obtain ⟨cu,vy⟩ := (mem_filter.mp (pick_sub _ z)).2
    change v=y at vy
    subst v
    have last : Adj H u y := .inl (mem_union_right _ (mem_biUnion.mpr
      ⟨(c,y),mem_product.mpr ⟨cs,mem_univ _⟩,z⟩))
    exact .inr ⟨3,le_rfl,.step (spoke a) (.step (spoke cu).rev (.step last (.nil _)))⟩
  refine ⟨Sub.of_subset (fun e m => (emitted m).1),Sub.of_subset ?_,?_,?_,?_⟩
  · rintro ⟨u,v⟩ h
    exact (mem_filter.mp (first_sub _ _ (mem_rows.mp h))).2
  · intro u
    have eq : out R u = first d (out G u) := by ext; simp [R,pay,out]
    rw [eq,first_size]; exact min_le_left ..
  · have size := rows_size (f:=color G S) (d:=1) (fun x => by rw [color,first_size];exact min_le_left ..)
    have count := unionBound (S ×ˢ (univ : Finset V)) (fun p => pick (bucket G S p)) 1 (fun p _ => pick_one _)
    rw [card_product,card_univ,Nat.mul_one] at count
    rw [Nat.mul_one] at size
    exact (card_union_le ..).trans (Nat.add_le_add size count)
  · intro x y e
    exact e.elim one fun a => (one a).imp Adj.rev Within.rev

omit [Fintype V] in
theorem exclude {T L : Finset V} {d : ℕ} {v : V} (sub : L ⊆ T)
    (count : L.card = d) (small : ∀ z ∈ L, z < v) : v ∉ first d T := by
  intro mem
  have s : insert v L ⊆ first d T := insert_subset mem fun z m => by
    by_contra a
    exact lt_asymm (small z m) (earlier mem (sub m) a)
  have n : v ∉ L := fun a => lt_irrefl _ (small _ a)
  have t := card_le_card s
  rw [card_insert_of_notMem n,count,first_size] at t
  omega

end DynamicSpanners.Outgoing
