import Switch.Router
import Obstacle.Sphere
namespace VeryFaulty.Unit.Switch
open Matching AB
variable {d e m g : ℕ} {I J R : Type}
abbrev Wide (m g : ℕ) := (g+1)*m
def widen (g : ℕ) (x : Fin m) : Fin (Wide m g) :=
  ⟨x.val,by unfold Wide; rw [Nat.succ_mul]; omega⟩

/-- Left coordinates translate back by the left direction.
Right coordinates do not move until entering the layered graph. -/
theorem splitBox (u : I ↪ Box d m) (v : J ↪ Box e m) (w : R ↪ Box (d+e) m)
    (hu : ∀ a b, norm (u a) = norm (u b)) (hv : ∀ a b, norm (v a) = norm (v b)) :
    Nonempty (Geometry R I J (Box (d+e) (Wide m g)) (Grid (d+e) (Wide m g) g) g) := by
  let E : Fin (d+e) ≃ Fin d ⊕ Fin e := Fintype.equivOfCardEq (by simp)
  let f : I × J ↪ Box (d+e) (Wide m g) := {
    toFun := fun a k => widen g (Sum.elim (u a.1) (v a.2) (E k))
    inj' := by
      intro a b h
      apply Prod.ext
      · apply u.injective
        funext i
        apply Fin.ext
        simpa only [E.apply_symm_apply,Sum.elim_inl,widen] using
          congrArg Fin.val (congrFun h (E.symm (.inl i)))
      · apply v.injective
        funext j
        apply Fin.ext
        simpa only [E.apply_symm_apply,Sum.elim_inr,widen] using
          congrArg Fin.val (congrFun h (E.symm (.inr j))) }
  have add (a : I × J) : norm (f a) = norm (u a.1) + norm (v a.2) := by
    let F := fun k => (Sum.elim (u a.1) (v a.2) k).val ^ 2
    exact (Fintype.sum_equiv E _ F (fun _ => rfl)).trans (Fintype.sum_sum_type F)
  have flat (a b) : norm (f a) = norm (f b) := by rw [add,add,hu a.1 b.1,hv a.2 b.2]
  let back := fun i k => Sum.elim (fun x => m - (u i x).val) (fun _ => 0) (E k)
  let ahead := fun j k => Sum.elim (fun _ => m) (fun y => (v j y).val) (E k)
  have hb (i k) : back i k ≤ m := by unfold back; cases E k <;> simp
  have ha (j k) : ahead j k ≤ m := by unfold ahead; cases E k <;> simp
  let a := fun r i k => Parabola.offset (w r k) _ (hb i k) (Fin.last g)
  let b := fun r j k => widen g (Parabola.offset (w r k) _ (ha j k) (Fin.last g))
  refine ⟨layered f flat g,a,b,?_,?_⟩
  · intro i r s h
    apply w.injective
    funext k
    exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val (congrFun h k)))
  · intro r i j
    change place f (a r i) (i,j) (Fin.last g) = b r j
    funext k
    apply Fin.ext
    have sum : back i k + (f (i,j) k).val = ahead j k := by
      simp only [back,ahead,f,Function.Embedding.coeFn_mk,widen]
      cases E k <;> simp
    simp only [a,b,place,widen,Parabola.offset,Fin.val_last,← sum,mul_add,add_assoc]
end VeryFaulty.Unit.Switch
