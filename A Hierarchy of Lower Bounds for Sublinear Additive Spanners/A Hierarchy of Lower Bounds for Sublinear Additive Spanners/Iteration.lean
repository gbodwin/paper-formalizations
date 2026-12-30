import Repeat
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)


/-- The order starts at one. The first replacement can be asymmetric.
At every later stage the two port sets have the same cardinality. -/
def dist (l γ k : ℕ) := γ*(2*k*l+1)*(2*l-1)^k
structure Stage (l γ k : ℕ) (V X Y : Type) where
  left : X ↪ V
  right : Y ↪ V
  sep : ∀ x y, left x ≠ right y
  pairs : Finset (X × Y)
  B : Basis V left right pairs (dist l γ k) ((2*l-1)^k)
  h : ℕ
  low : Floor B h
  bound : h ≤ dist l γ k
  spread : dist l γ k - h ≤ (γ-1)*(2*l-1)^k

variable {k : ℕ} (S : Stage l γ k V X Y) (p : Label F ≃ X) (s : Label J ≃ Y)
def plugs : Unequal.Ports F J V :=
  ⟨p.toEmbedding.trans S.left,s.toEmbedding.trans S.right,fun _ _ => S.sep _ _⟩

theorem formula : cost l (γ*(2*l-1)^(k+1)) (dist l γ k)=dist l γ (k+1) := by
  unfold cost dist
  rw [pow_succ];ring

variable [Inhabited V]
def grow (hl : 2≤l) (hg : 0<γ) :
    Stage l γ (k+1) (Expanded F J (γ*(2*l-1)^(k+1)) V) (Site F J) (Site F J) := by
  let P := plugs F J S p s
  let t := γ*(2*l-1)^(k+1)
  have ht : 0<t := Nat.mul_pos hg (Nat.pow_pos (by omega))
  have h : (2*l-1)*(dist l γ k+2*(2*l-1)^k-S.h) ≤ 2*t := by
    unfold t;rw [pow_succ',← width]
    exact enough hg S.spread
  have m := continueGap (t:=t) (l:=l) S.bound S.spread
  let B := promote F J P p s S.B S.low S.bound h (fun _ => rfl) (fun _ => rfl) hl ht
  let L := nextFloor F J P p s S.B S.low S.bound h (fun _ => rfl) (fun _ => rfl) hl ht
  have recast {a b : ℕ} (u : a = dist l γ (k+1)) (v : b=(2*l-1)^(k+1))
      (C : Basis (Expanded F J t V) (start F J t) (last F J t) (chosen F J p s S.pairs) a b)
      (H : Floor C (cost l t S.h)) (_w : cost l t S.h≤a ∧ a-cost l t S.h≤(γ-1)*b) :
      Σ C' : Basis (Expanded F J t V) (start F J t) (last F J t)
        (chosen F J p s S.pairs) (dist l γ (k+1)) ((2*l-1)^(k+1)), Floor C' (cost l t S.h) := by
    subst a b
    exact ⟨C,H⟩
  let C := recast formula (pow_succ' _ _).symm B L m
  rw [show cost l t (dist l γ k)=_ from formula,← pow_succ'] at m
  exact ⟨⟨start F J t,fun _ _ e => (Prod.mk.inj (Sum.inl.inj e)).2⟩,
    ⟨last F J t,fun _ _ e => (Prod.mk.inj (Sum.inl.inj e)).2⟩,
    fun x y e => Bool.false_ne_true (Prod.mk.inj (Sum.inl.inj e)).1,_,C.1,_,C.2,m.1,m.2⟩

theorem scale (hl : 2≤l) (hg : 0<γ) :
    (grow F J S p s hl hg).pairs.card=F.modulus*J.modulus*S.pairs.card :=
  number F J p s (A:=S.pairs) hl
end Tower
end
