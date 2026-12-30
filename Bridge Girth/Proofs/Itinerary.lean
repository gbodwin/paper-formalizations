import TripleSum
set_option autoImplicit false
namespace Bridge.Clean.Time.Nest.Scale
open Dye
variable {P V : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {k b h : Nat} {q a t r c i j w : P}
  {x y z u v X Y : V} {F : Levels s E A b h}

inductive Run (E : Edge P V) : List P → V → V → Prop where
 | nil {x : V} : Run E [] x x
 | step {a : P} {l : List P} {x y z : V} : E a x y → Run E l y z → Run E (a::l) x z

variable {l : List P}
theorem encode (f : Run E l x y) (r : P) :
    ∃ (d : Nat → P) (v : Nat → V), v 0 = x ∧ v l.length = y ∧
      (∀ i, i < l.length → E (d i) (v i) (v (i+1))) ∧
      (∀ i (m : i < l.length), d i = l[i]) := by
  induction f with
  | @nil z => exact ⟨fun _ => r, fun _ => z,rfl,rfl,by simp,by simp⟩
  | @step a l x y z e _ ih =>
    obtain ⟨d,v,h0,hl,hf,hm⟩ := ih
    refine ⟨fun n => Nat.casesOn n a d,fun n => Nat.casesOn n x v,rfl,hl,?_,?_⟩
    · intro i m
      cases i with
      | zero => exact (show E a x (v 0) by rw [h0]; exact e)
      | succ i => exact hf i (Nat.lt_of_succ_lt_succ m)
    intro i m
    cases i with
    | zero => rfl
    | succ i => exact hm i (Nat.lt_of_succ_lt_succ m)

theorem block (L : Law E A s k) (river : E r x y) (f : Run E l x y)
    (nd : l.Nodup) (before : ∀ p ∈ l, A p r) (lim : l.length+1 ≤ k) : False := by
  obtain ⟨d,v,h0,hl,hf,hm⟩ := encode f r
  have prior : ∀ i, i < l.length → A (d i) r := by
    intro i m; rw [hm i m]; exact before _ (List.getElem_mem m)
  apply L.path (v := v) (e := d) (r := r) _ lim
  · intro i j lt b
    rw [hm i (Nat.lt_trans lt b),hm j b]
    exact List.pairwise_iff_getElem.mp nd i j (Nat.lt_trans lt b) b lt
  refine ⟨?_,by rw [h0,hl]; exact river,hf,prior,fun i m => distinct L (prior i m)⟩
  by_cases e : l.length = 0
  · rw [e,h0] at hl; exact False.elim (L.sys.irr (hl ▸ river : E r y y))
  omega

end Bridge.Clean.Time.Nest.Scale
