import SubsetFT.RecordedBlock
namespace SubsetFT.Costs
open Directed Sharp Rect Scale Std Path Path.Plan
variable {n L K k q N : Nat}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A]
variable {F : Plan n A} {W X S : Hit.V n} {P : Fin n → Fin n → Prop}

open Select Review
variable {x t y : Fin n} {z : Option (Fin n)} {h : A → Nat}

abbrev Table (n : Nat) := Fin n → Fin n → Edges n × Nat

def initial (F : Plan n A) (S : Hit.V n) (B : Table n) : Edges n :=
  ((List.finRange n).map fun v => (F.p v,v)) ++
    (cross (List.finRange n) S).flatMap fun i => (B i.1 i.2).1

def Correct (F : Plan n A) (h : A → Nat) (S : Hit.V n) (B : Table n) :=
  F.H = initial F S B ∧ ∀ x t, t ∈ S → Boundary F h x t (B x t).1 (B x t).2

theorem buildTable (F : Plan n A) (h : A → Nat) (S : Hit.V n) :
    ∃ (D : Edges n) (ct : ∀ i j, tree F.G F.p i j → (i,j) ∈ D) (B : Table n),
      Correct {F with H := D,ct := ct} h S B := by
  have ex : ∀ x t, ∃ p : Edges n × Nat, Boundary F h x t p.1 p.2 := by
    intro x t
    obtain ⟨D,m,b⟩ := record F h x t
    exact ⟨(D,m),b⟩
  let B := fun x t => Classical.choose (ex x t)
  have ct : ∀ i j, tree F.G F.p i j → (i,j) ∈ initial F S B := by
    rintro i j ⟨_,rfl⟩
    exact List.mem_append_left _ (List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩)
  exact ⟨initial F S B,ct,B,rfl,fun x t _ => Classical.choose_spec (ex x t)⟩

theorem initialSize {B : Table n} (v : Correct F h S B) :
    F.H.length ≤ n+n*S.length*2 := by
  rw [v.1,initial,List.length_append,List.length_map,List.length_finRange,List.length_flatMap]
  have b := sumBound (cross (List.finRange n) S) (fun i => (B i.1 i.2).1.length)
    2 (fun i hi => slots (v.2 i.1 i.2 (cross_mem.mp hi).2))
  rw [cross_len,List.length_finRange] at b
  exact Nat.add_le_add_left b _

/-- Lemma 28 with the selected boundary list fixed once before all blocks.
Any valid table works. The two returned properties certify both unit distance
and literal containment of every selected replacement in the demand class. -/
theorem paper28 {B : Table n} (un : Unique F.G F.w) (r : Hops F.w h) (v : Correct F h S B)
    (nd : S.Nodup) (nx : X.Nodup) (chain : Chain F X) (size : X.length ≤ L)
    (hx : ∀ x, x ∈ X → F.anc y x ∧ level F.G F.s x < level F.G F.s y + L)
    (far : ∀ u, z = some u → level F.G F.s y + 2*L ≤ level F.G F.s u) :
    ∃ Z : Edges n, Z.length^4 ≤ 75^4*(region F y z).length^4*S.length^3*L^2 ∧
      ∀ x, x ∈ X → ∀ t, t ∈ S → (B x t).2 < L →
        Supports F.G (unit n) F.s t (.vertex x) (Z ++ F.H) ∧
        ∀ l, Pick (F.C x) F.w F.s t l → Pick (F.store x Z) F.w F.s t l := by
  have sub : X ⊆ region F y z := by
    intro x m
    obtain ⟨b,l⟩ := hx x m
    refine mem_region.mpr ⟨b,?_⟩
    intro u eq bad
    have := r.up bad
    have := far u eq
    omega
  have sc : Scope F (region F y z) X S (fun x t => (B x t).2 < L) := by
    intro x m t p short
    refine .inl (recorded r (v.2 x t p) ?_ short (hx x m).1 (hx x m).2 far)
    rw [v.1]
    intro e he
    exact List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨(x,t),cross_mem.mpr ⟨List.mem_finRange _,p⟩,he⟩)
  obtain ⟨Z,l,k⟩ := completeChain chain nd sc (nx.length_le_of_subset sub)
  refine ⟨Z,Nat.le_trans l (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left size _)),?_⟩
  intro x m t p short
  have g := k x m t p short
  constructor
  · rintro _ ⟨_,q,d⟩
    obtain ⟨_,w,eq⟩ := r.lift q
    obtain ⟨_,b,le⟩ := g _ ⟨_,w,le_refl _⟩
    exact ⟨_,r.lower b,by rw [← eq] at d;exact Nat.le_trans (r.mono le) d⟩
  exact fun _ pick => force un (cutSub _ _) forget pick g
end SubsetFT.Costs
