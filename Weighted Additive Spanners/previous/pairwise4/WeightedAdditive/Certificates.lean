import WeightedAdditive.RealSlack
import Mathlib.Tactic.DeriveFintype
open Finset
open scoped Classical
noncomputable section
namespace WA
variable {V : Type} {G : Graph V} {F H A B : Ed V} {Z Y : Finset V}
  {x y z : V} {a b c : ℝ} {i j d : ℕ}

variable [Fintype V]

def undirected (R : V → V → Prop) : Ed V :=
  univ.biUnion fun u => (univ.filter (R u)).image fun v => s(u,v)

@[simp] theorem mem_undirected {R : V → V → Prop} :
    s(x,y) ∈ undirected R ↔ R x y ∨ R y x := by
  constructor
  · intro h
    obtain ⟨u,_,q⟩ := mem_biUnion.mp h
    obtain ⟨v,hv,eq⟩ := mem_image.mp q
    rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl (mem_filter.mp hv).2
    · exact Or.inr (mem_filter.mp hv).2
  have inc : ∀ u v, R u v → s(u,v) ∈ undirected R :=
    fun u v e => mem_biUnion.mpr ⟨u,mem_univ _,mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,e⟩)⟩
  rintro (h|h)
  · exact inc _ _ h
  rw [Sym2.eq_swap]
  exact inc _ _ h

theorem every_edge {R : V → V → Prop} {Q : Sym2 V → Prop}
    (h : ∀ x y, R x y → Q s(x,y)) : ∀ e ∈ undirected R, Q e := by
  intro e he
  obtain ⟨u,_,f⟩ := mem_biUnion.mp he
  obtain ⟨v,hv,rfl⟩ := mem_image.mp f
  exact h u v (mem_filter.mp hv).2

def Initialized (G : Graph V) (F : Ed V) (d : ℕ) :=
  ∃ R : V → Finset V, (∀ u, R u ⊆ nbr G.E u ∧ #(R u) ≤ d ∧
    ∀ v ∈ nbr G.E u, v ∉ R u → #(R u) = d ∧ ∀ z ∈ R u, G.w s(u,z) ≤ G.w s(u,v)) ∧
    F = univ.biUnion (fun u => (R u).image fun v => s(u,v))

theorem initialized {R : V → V → Prop} (hl : Light G (undirected R) d)
    (small : ∀ u v, R u v → #(nbr (undirected R) u) ≤ d) :
    Initialized G (undirected R) d := by
  let F := undirected R
  choose N sub sz opt using fun u : V => cheapest (fun z => G.w s(u,z)) (nbr F u) d
  refine ⟨N,?_,?_⟩
  · intro u
    refine ⟨fun v hv => mem_nbr.mpr (hl.1 (mem_nbr.mp (sub u hv))),sz u,?_⟩
    intro v hv ne
    by_cases e : v ∈ nbr F u
    · exact opt u v e ne
    obtain ⟨A,ca,ha⟩ := hl.2 u v (mem_nbr.mp hv) (mt mem_nbr.mpr e)
    by_cases inc : A ⊆ N u
    · have eq := eq_of_subset_of_card_le inc ((sz u).trans ca.ge)
      rw [← eq]
      exact ⟨ca,fun z hz => (ha z hz).2⟩
    obtain ⟨r,hr,hne⟩ := not_subset.mp inc
    obtain ⟨eq,le⟩ := opt u r (mem_nbr.mpr (ha r hr).1) hne
    exact ⟨eq,fun z hz => (le z hz).trans (ha r hr).2⟩
  apply Subset.antisymm
  · apply every_edge
    intro u v h
    have mem : v ∈ N u := by
      have e : v ∈ nbr F u := mem_nbr.mpr (mem_undirected.mpr (.inl h))
      by_contra ne
      have eq := eq_of_subset_of_card_le (sub u) ((small u v h).trans (opt u v e ne).1.ge)
      exact ne (eq.symm ▸ e)
    exact mem_biUnion.mpr ⟨u,mem_univ _,mem_image_of_mem _ mem⟩
  intro e he
  obtain ⟨u,_,f⟩ := mem_biUnion.mp he
  obtain ⟨v,hv,rfl⟩ := mem_image.mp f
  exact mem_nbr.mp (sub u hv)

omit [Fintype V] in
theorem potential (f : V → ℝ)
    (lip : ∀ u v, s(u,v) ∈ F → f v ≤ f u + G.w s(u,v))
    (p : Can G F x y a) : f y ≤ f x + a := by
  obtain ⟨b,le,A,Z,q⟩ := p
  apply le_trans _ (add_le_add_right le _)
  clear le
  generalize eq : 0 = i at q
  induction q with
  | nil => simp
  | @step u v t b m A Z e q ih =>
    have h : s(u,v) ∈ F := by
      by_contra ne
      simp [miss,ne] at eq; omega
    simp [miss,h] at eq
    linarith [ih eq,lip u v h]

omit [Fintype V] in
theorem attained {f : V → ℝ} (lip : ∀ u v, s(u,v) ∈ G.E → f v ≤ f u + G.w s(u,v))
    (sub : F ⊆ G.E) (route : Can G F x y a) (bound : f x + a ≤ f y) :
    Can G F x y (dist G x y) := by
  have d := potential f lip (exactRoute ⟨_,route.mono sub⟩)
  exact route.weaken (by linarith)

def near (G : Graph V) (F : Ed V) (x y : V) :=
  ∃ z, s(y,z) ∈ F ∧ Can G F x z (dist G x z)

def fresh (G : Graph V) (F H : Ed V) (S : Finset V) :=
  (S ×ˢ univ).filter fun p => near G H p.1 p.2 ∧ ¬near G F p.1 p.2

end WA
