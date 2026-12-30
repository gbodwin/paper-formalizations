import Selective
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)

variable {left : X → V} {right : Y → V} {A : Finset (X × Y)}
  (p : Label F ≃ X) (s : Label J ≃ Y)
  (B : Basis V left right A d r)

variable [Inhabited V] (L : Floor B h)
  (a : ∀ x, P.left x = left (p x)) (b : ∀ y, P.right y = right (s y))
  (hl : 2≤l) (ht : 0<t) (lo : h ≤ d) (slack : (2*l-1)*(d+2*r-h)≤2*t)

include a b hl ht lo slack L in
theorem detour (f : Site F J × Site F J → Prop) (q : Query F J) (m : child F J p s q ∈ A)
    {n} (path : Walk (product F J P p s B t f) (start F J t q.x)
      (last F J t (request F J q).2) n) :
    cost l t d + (if f (request F J q) then 0 else 2*((2*l-1)*r)) ≤ n := by
  let z := child F J p s q
  let g : X × Y → Prop := fun w => w≠z ∨ f (request F J q)
  let k := d + (if f (request F J q) then 0 else 2*r)
  have long (j) (e : Walk (B.mask g) (left z.1) (right z.2) j) : k ≤ j := by
    simpa [g,k] using B.gap g z m j e
  have hk : h ≤ k := le_trans lo (Nat.le_add_right _ _)
  have sm : (2*l-1)*(k-h) ≤ 2*t :=
    le_trans (Nat.mul_le_mul_left _ (by unfold k;split <;> omega)) slack
  obtain ⟨R,s0,w,bra,high⟩ := height (B.sym g) long (L.lo _) (L.hi _) hk (L.lip g)
  have useR (i) (u v : V) (e : inner F J p s B f i (site F J q i) u v) :
      near (R u) (R v) := by
    apply high u v
    refine B.mono (gate F J p s f i (site F J q i)) g ?_ _ _ e
    intro y h
    by_cases e : y=z
    · exact Or.inr (h q e.symm rfl)
    exact Or.inl e
  have m0 := longer F J P q hl ht (H:=L.H) (R:=R)
    (fun x => by rw [a,L.lo]) (fun y => by rw [b,L.hi])
    (by rw [a];exact s0) (by rw [b];exact w) hk sm bra
    (E:=inner F J p s B f) (fun _ _ => L.lip _) useR path
  unfold cost k at m0
  unfold cost
  split_ifs at m0 ⊢
  · simpa using m0
  convert m0 using 1
  ring

def promote (L : Floor B h) (lo : h ≤ d) (slack : (2*l-1)*(d+2*r-h)≤2*t)
    (a : ∀ x, P.left x = left (p x)) (b : ∀ y, P.right y = right (s y))
    (hl : 2≤l) (ht : 0<t) :
    Basis (Expanded F J t V) (start F J t) (last F J t) (chosen F J p s A)
      (cost l t d) ((2*l-1)*r) where
  mask := product F J P p s B t
  sym _ _ _ e := Or.symm e
  mono _ _ h := more F J P p s B h
  safe f w m ok := by
    obtain ⟨q,rfl,z⟩ := selected F J p s m
    apply travel F J P (inner F J p s B f) q hl ht (fun i x => B.sym _)
    intro i
    rw [a,b]
    apply B.safe _ (child F J p s q) z
    intro u e j
    rw [owner F J p s e j]
    exact ok
  gap f w m n path := by
    obtain ⟨q,rfl,z⟩ := selected F J p s m
    exact detour F J P p s B L a b hl ht lo slack f q z path

end Tower
end
