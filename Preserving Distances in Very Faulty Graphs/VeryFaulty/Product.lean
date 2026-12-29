import VeryFaulty.Chaining
namespace VeryFaulty.Unit
open Finset Sum
namespace Forest

variable (T : Tree) {m : ℕ}
noncomputable def arcs (m : ℕ) : Edges (Fin m × T.V) := by
  classical
  exact univ.filter fun (a,b) => a.1 = b.1 ∧ (a.2,b.2) ∈ T.graph

def inject (i : Fin m) (x : T.V) := (i,x)
def root (i : Fin m) := (i,T.root)
noncomputable def tree (i : Fin m) : Tree where
  V := Fin m × T.V
  L := Fin m × T.L
  graph := arcs T m
  root := root T i
  leaf z := (z.1,T.leaf z.2)

theorem mem {i j : Fin m} {x y : T.V} :
    ((i,x),(j,y)) ∈ arcs T m ↔ i = j ∧ (x,y) ∈ T.graph := by simp [arcs]

theorem clean (h : Clean T.graph) : Clean (arcs T m) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ hh he
  exact h ((mem T).mp hh).2 ((mem T).mp he).2

theorem inj (i : Fin m) (h : Function.Injective T.leaf) : Function.Injective (tree T i).leaf := by
  intro x y he
  exact Prod.ext (Prod.mk.inj he).1 (h (Prod.mk.inj he).2)

theorem select {h b : ℕ} (g : Good T h b) (i : Fin m) (x : T.L) :
    Select (tree T i) h b (i,x) := by
  obtain ⟨F,hf,hc,d,hd,p,φ,hφ,h0,hx,ho⟩ := g.choose x
  let I := lift (inject T i) F
  let ψ := fun z : Fin m × T.V => if z.1 = i then φ z.2 else d+2
  refine ⟨I,?_,card_image_le.trans hc,d,hd,?_,ψ,?_,?_,?_,?_⟩
  · intro z hz
    obtain ⟨⟨u,v⟩,he,rfl⟩ := mem_image.mp hz
    exact (mem T).mpr ⟨rfl,hf he⟩
  · change Walk (arcs T m \ I) one (i,T.root) (i,T.leaf x) d
    apply walk_map p (inject T i)
    intro u v he
    obtain ⟨huv,hn⟩ := mem_sdiff.mp he
    refine mem_sdiff.mpr ⟨(mem T).mpr ⟨rfl,huv⟩,?_⟩
    intro hz
    obtain ⟨⟨a,b⟩,h,he⟩ := mem_image.mp hz
    simp [mapEdge,inject] at he
    exact hn (he.1 ▸ he.2 ▸ h)
  · change Feasible (arcs T m \ I) one ψ
    rintro ⟨u,a⟩ ⟨v,b⟩ he
    obtain ⟨hh,hn⟩ := mem_sdiff.mp he
    obtain ⟨rfl,hab⟩ := (mem T).mp hh
    by_cases hui : u = i
    · subst u
      have := hφ (mem_sdiff.mpr ⟨hab,fun he => hn (lift_mem (inject T i) he)⟩)
      simpa [ψ,one] using this
    · simp [ψ,hui]
  · simp [ψ,tree,root,h0]
  · simp [ψ,tree,hx]
  · rintro ⟨j,y⟩ hne
    by_cases hj : j = i
    · subst j
      simpa [tree,ψ] using ho y (fun h => hne (by rw [h]))
    · simp [tree,ψ,hj]

end Forest
open Forest

structure Product where
  V : Type
  [fv : Fintype V]
  [de : DecidableEq V]
  E : Edges V
  S : Finset V
  T : Finset V

attribute [instance] Product.fv Product.de

theorem product_core {S T : Tree} {f a b : ℕ} (gs : Good S f a) (gt : Good T f b)
    (s t : ℕ) (hs : 0 < s) (ht : 0 < t) :
    ∃ P : Product, Fintype.card P.V = s*Fintype.card S.V+t*Fintype.card T.V ∧
      Clean P.E ∧ P.S.card = s ∧ P.T.card = t ∧ Disjoint P.S P.T ∧
      ∀ H, FT P.E H one (P.S ×ˢ P.T) (2*f) 1 →
        s*Fintype.card S.L*(t*Fintype.card T.L) ≤ H.card := by
  let X := tree S (⟨0,hs⟩ : Fin s)
  let Y := tree T (⟨0,ht⟩ : Fin t)
  let l := fun i : Fin s => (inl (root S i) : (Fin s × S.V) ⊕ (Fin t × T.V))
  let r := fun j : Fin t => (inr (root T j) : (Fin s × S.V) ⊕ (Fin t × T.V))
  refine ⟨⟨(Fin s × S.V) ⊕ (Fin t × T.V),core X Y,univ.image l,univ.image r⟩,?_,
    clean_join (clean S gs.simple) (clean T gt.simple),?_,?_,?_,?_⟩
  · change Fintype.card ((Fin s × S.V) ⊕ (Fin t × T.V)) = _
    simp
  · change (univ.image l).card = s
    rw [card_image_of_injective (f := l) _ (fun i j h => (Prod.mk.inj (inl.inj h)).1)]
    simp
  · change (univ.image r).card = t
    rw [card_image_of_injective (f := r) _ (fun i j h => (Prod.mk.inj (inr.inj h)).1)]
    simp
  · apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,he⟩ := mem_image.mp hy
    cases he
  intro H ft
  by_contra! hn
  have hc : H.card < Fintype.card X.L * Fintype.card Y.L := by
    change H.card < Fintype.card (Fin s × S.L) * Fintype.card (Fin t × T.L)
    simpa using hn
  obtain ⟨⟨i,x⟩,⟨j,y⟩,missing⟩ := missing_link (inj S _ gs.inj) (inj T _ gt.inj) H hc
  have h := omission (select S gs i x) (select T gt j y) H ft.1 missing
  rw [← two_mul] at h
  exact h.blocks (mem_product.mpr ⟨mem_image_of_mem l (mem_univ i),mem_image_of_mem r (mem_univ j)⟩)
    (by decide) ft

theorem forest_budget {s n f : ℕ} (hs : 0 < s) (hf : 0 < f)
    (hn : 6*s*(f+1)*(4*(f+1)+1)^(f+1) ≤ n) :
    ∃ (T : Tree) (b : ℕ), Good T f b ∧ 2*(s*Fintype.card T.V) ≤ n ∧
      s*n^f ≤ (24*f)^f * (s*Fintype.card T.L)^(f+1) := by
  obtain ⟨d,hd,hcap,hu⟩ := choose_d (by positivity) (by omega) hn
  obtain ⟨T,b,g,hb,hl,hc⟩ := selectors d hd f
  refine ⟨T,b,g,?_,?_⟩
  · exact (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left s hc)).trans
      ((le_of_eq (by ring : 2*(s*(3*(f+1)*(d+1)^(f+1))) = 6*s*(f+1)*(d+1)^(f+1))).trans hcap)
  rw [hl]
  have hconst : 2*(6*s*(f+1)) ≤ 24*f*s := by
    calc
      _ ≤ 2*(6*s*(2*f)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ = _ := by ring
  calc
    _ ≤ s*(24*f*s*d^(f+1))^f :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hu.trans (Nat.mul_le_mul_right _ hconst)) _)
    _ = _ := by rw [mul_pow,mul_pow,mul_pow,mul_pow s,← pow_mul,← pow_mul,mul_comm (f+1)]; ring

/-- B.9, with independent terminal set sizes, at most n vertices.
The budget n on the left is at least the actual vertex count. -/
theorem theoremB9 (s t n f : ℕ) (hs : 0 < s) (ht : 0 < t) (hf : 0 < f)
    (hn : 6*max s t*(f+1)*(4*(f+1)+1)^(f+1) ≤ n) :
    ∃ P : Product, Fintype.card P.V ≤ n ∧ Clean P.E ∧ P.S.card = s ∧ P.T.card = t ∧
      Disjoint P.S P.T ∧ ∀ H, FT P.E H one (P.S ×ˢ P.T) (2*f) 1 →
        s*t*n^(2*f) ≤ (24*f)^(2*f)*H.card^(f+1) := by
  obtain ⟨S,a,gs,ns,ls⟩ := forest_budget hs hf (Nat.le_trans (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 6 (le_max_left _ _)))) hn)
  obtain ⟨T,b,gt,nt,lt⟩ := forest_budget ht hf (Nat.le_trans (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 6 (le_max_right _ _)))) hn)
  obtain ⟨P,np,cp,sp,tp,dp,fp⟩ := product_core gs gt s t hs ht
  refine ⟨P,by omega,cp,sp,tp,dp,?_⟩
  intro H hft
  calc
    _ = (s*n^f)*(t*n^f) := by rw [two_mul,pow_add]; ring
    _ ≤ _ := Nat.mul_le_mul ls lt
    _ = (24*f)^(2*f)*(s*Fintype.card S.L*(t*Fintype.card T.L))^(f+1) := by
      rw [two_mul,pow_add,mul_pow (s*Fintype.card S.L)]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (fp H hft) _)
end VeryFaulty.Unit
