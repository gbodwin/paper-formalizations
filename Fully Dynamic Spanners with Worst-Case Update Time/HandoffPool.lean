import HandoffMaster
namespace DynamicSpanners.Regroup.Link
open Finset
variable {V : Type*} [LinearOrder V] [Fintype V]

def indices (V : Type*) [LinearOrder V] [Fintype V] :=
  (univ : Finset V) ×ˢ range (Fintype.card V+1)

def row (g : Scene V) (p : V × ℕ) : Block V := (p.1,g.cells p.1 p.2)
def collect (g : Scene V) := (indices V).image (row g)

theorem bank_rows (s : Bank V) (K : ℕ) (u : V) {X : Finset V} (p : X.Nonempty) :
    (u,X) ∈ collect (s.view K) ↔ (u,X) ∈ s.book K := by
  constructor
  · intro m
    obtain ⟨⟨v,j⟩,_,e⟩ := mem_image.mp m
    change (v,blockAt K (s.pos v) (nbr s.graph v).card j) = (u,X) at e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    obtain ⟨a,h⟩ := p
    obtain ⟨i,c,_⟩ := mem_image.mp h
    obtain ⟨b,w⟩ := mem_filter.mp c
    apply mem_biUnion.mpr
    refine ⟨v,mem_univ _,mem_image.mpr ⟨j,mem_range.mpr ?_,rfl⟩⟩
    rw [←w]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp b).le)
  · intro m
    obtain ⟨v,_,a⟩ := mem_biUnion.mp m
    obtain ⟨j,c,e⟩ := mem_image.mp a
    have z := mem_range.mp c
    apply mem_image.mpr
    refine ⟨(v,j),mem_product.mpr ⟨mem_univ _,mem_range.mpr ?_⟩,e⟩
    exact Nat.lt_succ_of_le ((Nat.le_of_lt_succ z).trans
      ((Nat.div_le_self ..).trans (card_le_univ _)))

theorem bank_union {A : Type*} [DecidableEq A] (s : Bank V) (K : ℕ)
    (f : Block V → Finset A) (z : ∀ u, f (u,∅) = ∅) :
    (collect (s.view K)).biUnion f = (s.book K).biUnion f := by
  ext x
  simp only [mem_biUnion]
  have e (r : Block V) (a : x ∈ f r) :
      r ∈ collect (s.view K) ↔ r ∈ s.book K := by
    obtain ⟨u,X⟩ := r
    apply bank_rows
    by_contra! n
    simp [n,z] at a
  exact ⟨fun ⟨r,m,a⟩ => ⟨r,(e r a).mp m,a⟩,fun ⟨r,m,a⟩ => ⟨r,(e r a).mpr m,a⟩⟩

theorem rem_eq (s : Bank V) (K d : ℕ) :
    residual d (collect (s.view K)) = residual d (s.book K) :=
  bank_union s K (fun r => addr r.1 (first d r.2)) (by simp [first,addr])

omit [Fintype V] in
theorem row_same (g : Scene V) (u : V) (p : Move V) (a : V × ℕ)
    (h : a ≠ (u,p.1)) : row (act g (.cell u p)) a = row g a := by
  obtain ⟨v,j⟩ := a
  by_cases e : v=u
  · subst v
    have m : j ≠ p.1 := by grind
    simp [row,act,run,m]
  · simp [row,act,e]

theorem only (d : ℕ) (g t : Scene V) (i : V × ℕ)
    (h : ∀ a, a ≠ i → row t a = row g a) :
    let f := fun r : Block V => addr r.1 (first d r.2)
    (residual d (collect g) \ residual d (collect t)) ⊆ (f (row g i) \ f (row t i)) := by
  intro f x m
  obtain ⟨b,n⟩ := mem_sdiff.mp m
  obtain ⟨r,mem,v⟩ := mem_biUnion.mp b
  obtain ⟨a,ma,rfl⟩ := mem_image.mp mem
  have no : x ∉ f (row t a) := fun z => n (mem_biUnion.mpr ⟨_,mem_image.mpr ⟨a,ma,rfl⟩,z⟩)
  by_cases y : a=i
  · subst a;exact mem_sdiff.mpr ⟨v,no⟩
  rw [h a y] at no
  exact False.elim (no v)

omit [Fintype V] in
theorem flip_prefix (d : ℕ) (X : Finset V) (x u : V) :
    edits (addr u (first d X)) (addr u (first d (flip X x))) ≤ 2 := by
  by_cases m : x ∈ X
  · have a := prefixAtom (X.erase x) u x d
    rw [insert_erase m,edits_comm] at a
    simpa [flip,m] using a
  simpa [flip,m] using prefixAtom X u x d

theorem single (g : Scene V) (u : V) (p : Move V) (d : ℕ) :
    edits (residual d (collect g)) (residual d (collect (act g (.cell u p)))) ≤ 2 := by
  have a := only d _ _ _ (row_same g u p)
  have b := only d _ _ (u,p.1) (fun a h => (row_same g u p a h).symm)
  apply (Nat.add_le_add (card_le_card a) (card_le_card b)).trans
  change edits (addr u (first d (g.cells u p.1)))
    (addr u (first d ((act g (.cell u p)).cells u p.1))) ≤ 2
  simpa [act,run] using flip_prefix d (g.cells u p.1) p.2 u

theorem rem_diff (K d : ℕ) (s : Bank V) (e : V × V) (kp : 0<K) (ok : s.ok) :
    edits (residual d (s.book K)) (residual d ((edit K s e).1.book K)) ≤ 12 := by
  have aux (g : Scene V) (ps : List (Op V)) :
      edits (residual d (collect g)) (residual d (collect (ps.foldl act g))) ≤ 2*ps.length := by
    induction ps generalizing g with
    | nil => simp [edits]
    | cons z zs ih =>
      rw [List.foldl_cons,List.length_cons,Nat.mul_succ,Nat.add_comm]
      apply (edits_tri _ (residual d (collect (act g z))) _).trans
      apply Nat.add_le_add _ (ih _)
      cases z with
      | cell u p => exact single g u p d
      | arc e => change edits (residual d (collect g)) (residual d (collect g)) ≤ 2;simp [edits]
      | idle e => simp [act,edits]
  obtain ⟨_,_,l,_,eq⟩ := edit_ok kp ok e
  rw [← rem_eq,← rem_eq,←eq]
  generalize h : (edit K s e).2 = ps at *
  cases ps with
  | nil => simp [edits]
  | cons z zs =>
    have y : z = .arc e := by unfold edit at h; exact (List.cons.inj h).1.symm
    subst z
    rw [List.foldl_cons]
    rw [List.length_cons] at l
    exact (aux (act (s.view K) (.arc e)) zs).trans (by omega)
end DynamicSpanners.Regroup.Link
