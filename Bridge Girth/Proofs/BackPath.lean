import AcyclicPrice
set_option autoImplicit false
namespace Bridge.Clean.Hop.Reverse
open Dye Core Time.Nest.Scale
variable {P V X : Type} {s t : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p H k L B T w : Nat}
  {R : V → V → Prop} {f : P → V → Nat} {r q : P} {x y z : V} {l : List P}


def Forward (E : Edge P V) (R : V → V → Prop) :=
  ∀ ⦃r x y⦄, E r x y → ¬ R y x

def Closed (R : V → V → Prop) := ∀ ⦃x y z⦄, R x y → R y z → R x z

def alongR (E : Edge P V) (R : V → V → Prop) : Edge P V :=
  fun r x y => E r x y ∧ R x y

theorem ending (tr : Closed R) (h : R x y) (a : Run (alongR E R) l y z) : R x z := by
  induction a with
  | nil => exact h
  | step e _ ih => exact ih (tr h e.2)

theorem joinEdge (D : Data E s ps vs) (tr : Closed R) (ok : Forward E R)
    (e : alongR E R r x y) (a : Run (alongR E R) l y z) (m : inc s r z) :
    alongR E R r x z := by
  have b := ending tr e.2 a
  have ne : x≠z := by
    intro h
    apply ok e.1
    subst z
    cases a with
    | nil => exact b
    | step g t => exact ending tr g.2 t
  exact ⟨(D.sys.total (D.sys.support e.1).1 m ne).resolve_right (fun h => ok h b),b⟩

theorem simplify (D : Data E s ps vs) (tr : Closed R) (ok : Forward E R)
    (a : Run (alongR E R) l x y) :
    ∃ i, i ⊆ l ∧ i.Nodup ∧ Run (alongR E R) i x y := by
  induction a with
  | nil => exact ⟨[],List.Subset.refl _,by simp,.nil⟩
  | @step r l x z y e _ ih =>
    obtain ⟨i,u,nd,t⟩ := ih
    by_cases m : r ∈ i
    · obtain ⟨b,c,_,_,rfl,h,g,k⟩ := cutRun t m
      have jump := joinEdge D tr ok e (concatRun h (.step g .nil)) (D.sys.support g.1).2
      exact ⟨r::c,List.Subset.trans (List.subset_append_right _ _)
        (List.Subset.trans u (List.subset_cons_of_subset _ (List.Subset.refl _))),
        (List.nodup_append.mp nd).2.1,.step jump k⟩
    exact ⟨_,List.cons_subset_cons _ u,List.nodup_cons.mpr ⟨m,nd⟩,.step e t⟩

theorem deny (D : Data E s ps vs) (o : Strict A) (free : ∀ k, Free E A k)
    (tr : Closed R) (ok : Forward E R) (e : E r x y)
    (a : Run (alongR E R) l x y) (early : ∀ q ∈ l, A q r) : False := by
  obtain ⟨i,u,nd,t⟩ := simplify D tr ok a
  have h : Run E i x y := by
    clear e a u nd early
    induction t with
    | nil => exact .nil
    | step g _ ih => exact .step g.1 ih
  exact block (Time.law D o (free (i.length+2)) (by omega)) e h nd
    (fun q m => early q (u m)) (by omega)

end Bridge.Clean.Hop.Reverse
