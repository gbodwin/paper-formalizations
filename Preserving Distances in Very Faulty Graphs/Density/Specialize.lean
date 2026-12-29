import Density.Geometry
namespace VeryFaulty.Unit.Density
open Finset Matching AB Sum
variable {D M h : ℕ} {I J C U A : Type}

def coords (p : Box D M × Box D M) : Vec (Fin D ⊕ Fin D) :=
  Sum.elim (fun k => (p.1 k).val) (fun k => (p.2 k).val)

theorem coords_inj : Function.Injective (coords (D := D) (M := M)) := by
  intro p q e
  apply Prod.ext
  · funext k
    apply Fin.ext
    simpa [coords] using congrFun e (inl k)
  · funext k
    apply Fin.ext
    simpa [coords] using congrFun e (inr k)

variable (f : A ↪ Box D M)
def move (s : Box D M × Box D M) (a : A × A) (i : Fin (h+1)) :=
  (place f s.1 a.1 i,place f s.2 a.2 i)

theorem linear (s : Box D M × Box D M) (a : A × A) (i : Fin (h+1)) (k : Fin D ⊕ Fin D) :
    coords (move f s a i) k = coords s k + (i.val : ℤ)*coords (f a.1,f a.2) k := by
  cases k <;> simp [coords,move,place,Parabola.offset]

theorem castSq {B : Type} (g : B → ℕ) (F : Finset B) :
    (↑(∑ i ∈ F, g i) : ℤ) = ∑ i ∈ F, (g i : ℤ) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert i F h ih => rw [sum_insert h,sum_insert h,Nat.cast_add,ih]

theorem radius (s : Box D M × Box D M) (a : A × A) (h : ℕ) :
    distSq (coords s) (coords (move f s a (Fin.last h))) =
      (h : ℤ)^2*((norm (f a.1) : ℤ) + norm (f a.2)) := by
  have eq : (∑ k, coords (f a.1,f a.2) k ^ 2) =
      (norm (f a.1) : ℤ) + norm (f a.2) := by
    rw [Fintype.sum_sum_type]
    simp [norm,coords,castSq]
  rw [← eq,mul_sum]
  apply sum_congr rfl
  intro k _
  rw [linear,Fin.val_last]
  ring

theorem recover (s : Box D M × Box D M) (a : A × A) (hh : 1 < h) (k : Fin D ⊕ Fin D) :
    ((h : ℤ)-1)*coords s k + coords (move f s a (Fin.last h)) k =
      h*coords (move f s a (⟨1,by omega⟩ : Fin (h+1))) k := by
  rw [linear,linear,Fin.val_last]
  push_cast
  ring

variable [Fintype I] [Fintype U]
/-- Any subset of the two-track sphere demands, with injective terminal
indexing. Each represented pair needs a label from which one can read
its first internal even junction (including its copy). -/
theorem productBound (hh : 1 < h) (ρ : ℕ) (flat : ∀ a, norm (f a) = ρ)
    (s : I ↪ Box D M × Box D M) (t : J ↪ C × Grid D M h × Grid D M h)
    (R : I → J → Prop) (T : Finset J) (lab : I → J → U)
    (read : U → C × Grid D M h × Grid D M h)
    (realize : ∀ i j, j ∈ T → R i j → ∃ a : A × A,
      (t j).2 = move f (s i) a (Fin.last h) ∧
      read (lab i j) = ((t j).1,move f (s i) a (⟨1,by omega⟩ : Fin (h+1))))
    {q : ℕ} (dense : Fintype.card I*T.card ≤ q*mass R T) :
    Fintype.card I*T.card ≤ (4*q)^(2*D+4)*Fintype.card U := by
  have bound := sphereBound R lab (fun i => coords (s i)) (fun j => coords (t j).2)
    (fun j => (t j).1) (coords_inj.comp s.injective)
    (fun _ _ e => t.injective (Prod.ext (Prod.mk.inj e).1 (coords_inj (Prod.mk.inj e).2)))
    (show (0 : ℤ) < h-1 by omega) (r := (h : ℤ)^2*((ρ : ℤ)+ρ)) (T := T)
  have e : Fintype.card (Fin D ⊕ Fin D) = 2*D := by simp [two_mul]
  rw [e] at bound
  refine bound ?_ ?_ dense
  · intro i j hj r
    obtain ⟨a,p,_⟩ := realize i j hj r
    rw [p,radius,flat,flat]
  intro i j u v hj hv r z eq
  obtain ⟨a,p,a'⟩ := realize i j hj r
  obtain ⟨b,w,b'⟩ := realize u v hv z
  have same := Prod.mk.inj (a'.symm.trans ((congrArg read eq).trans b'))
  refine ⟨same.1,fun k => ?_⟩
  rw [p,w,recover f _ _ hh,recover f _ _ hh,same.2]
end VeryFaulty.Unit.Density
