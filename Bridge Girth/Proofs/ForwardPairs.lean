import ForwardWindows
set_option autoImplicit false
namespace Bridge.Clean.Sampling
variable {P V X : Type} {s : Rows P V} {ps : List P} {vs : List V} {E : Edge P V}
  {a b q r t : P} {x y z u v : V} {h n d : Nat}

theorem Board.strict (D : Board E s ps vs) (p : Hit s E a b r x y)
    (w : Hit s E a b t u v) (ne : r≠t) : (E a x u ∧ E b y v) ∨ (E a u x ∧ E b v y) := by
  have ex : x≠u := by
    rintro rfl
    by_cases eq : y=v
    · subst v;exact ne (owner D.data (o:=false) rfl D.free (by decide) p.forward w.forward)
    rcases D.data.sys.total p.right w.right eq with i|i
    · exact Fan.noTri D.data.sys D.free (by decide) p.rightOther ne w.rightOther.symm
        p.forward i w.forward
    exact Fan.noTri D.data.sys D.free (by decide) w.rightOther ne.symm p.rightOther.symm
      w.forward i p.forward
  rcases D.data.sys.total p.left w.left ex with i|i
  · have ey : y≠v := by
      rintro rfl
      exact Fan.noTri D.data.sys D.free (by decide) w.leftOther.symm p.leftOther.symm ne.symm
        i w.forward p.forward
    exact .inl ⟨i,(D.data.sys.total p.right w.right ey).resolve_right (D.cross p w i)⟩
  have ey : v≠y := by
    rintro rfl
    exact Fan.noTri D.data.sys D.free (by decide) p.leftOther.symm w.leftOther.symm ne
      i p.forward w.forward
  exact .inr ⟨i,(D.data.sys.total w.right p.right ey).resolve_right (D.cross w p i)⟩

/-- For fixed base and ordered target pair, both generating rows, both
anchors and the target witness are forced for any non-diagonal event. -/
theorem injective (D : Board E s ps vs) {a' b' t' : P} {x' y' : V}
    (base : Hit s E a b r x y) (base' : Hit s E a' b' r x' y')
    (w : Hit s E a b t u v) (w' : Hit s E a' b' t' u v)
    (i : E a x u) (j : E b y v) (i' : E a' x' u) (j' : E b' y' v) :
    a=a' ∧ b=b' ∧ x=x' ∧ y=y' ∧ t=t' := by
  obtain ⟨rx,ry⟩ := D.data.sys.support base.forward
  obtain ⟨rx',ry'⟩ := D.data.sys.support base'.forward
  have aa := D.generator base.leftOther.symm base'.leftOther.symm rx rx' i i'
  have bb := D.generator base.rightOther.symm base'.rightOther.symm ry ry' j j'
  subst a' b'
  exact ⟨rfl,rfl,D.joint base.leftOther rx rx' base.left base'.left,
    D.joint base.rightOther ry ry' base.right base'.right,
    owner D.data (o:=false) rfl D.free (by decide) w.forward w'.forward⟩

theorem close {i j k l : Nat} (a : i≤k) (b : j≤l) (p : 2≤h)
    (same : (i+j)/(h-1)=(k+l)/(h-1)) : k-i≤h-2 ∧ l-j≤h-2 := by
  have x := Nat.div_add_mod (i+j) (h-1)
  have y := Nat.div_add_mod (k+l) (h-1)
  have z := Nat.mod_lt (k+l) (by omega : 0<h-1)
  rw [same] at x
  omega

open Dye
open scoped Classical

/-- Sum over all row-pair bins at once. Diagonal events contribute at most
one per witness, regardless of how many rows go through its anchors. -/
theorem lower {Y : Type} (l : List X) (keys : List Y) (f : X → Y) (pay : X → X → Prop)
    (nd : keys.Nodup) (nl : l.Nodup) (fit : ∀ i∈l, f i∈keys)
    (complete : ∀ i∈l, ∀ j∈l, f i=f j → i≠j → pay i j ∨ pay j i) :
    l.length*l.length ≤ keys.length*(l.length+2*total l (fun i => count l (pay i))) := by
  have b := Time.Trace.sqSum keys (mass l f)
  rw [Time.Nest.totalMass nd fit,← Time.Trace.flatten l f keys nd fit (mass l f)] at b
  apply Nat.le_trans b
  apply Nat.mul_le_mul_left
  have v : total l (fun i => mass l f (f i)) ≤ total l (fun i =>
      1 + count l (pay i) + count l (fun j => pay j i)) := by
    apply mon
    intro i a
    have sub' : select l (fun j => f j=f i) ⊆ i :: (select l (pay i) ++ select l (fun j => pay j i)) := by
      intro j m
      obtain ⟨e,g⟩ := sel.mp m
      by_cases u : i=j
      · subst j;exact .head _
      rcases complete i a j e g.symm u with h|h
      · exact .tail _ (List.mem_append_left _ (sel.mpr ⟨e,h⟩))
      exact .tail _ (List.mem_append_right _ (sel.mpr ⟨e,h⟩))
    have x := (sub.nodup nl).length_le_of_subset sub'
    rw [List.length_cons,List.length_append] at x
    unfold mass count
    omega
  have flip : total l (fun i => count l (fun j => pay j i))=total l (fun i => count l (pay i)) := by
    simp only [← flags]
    exact swap l l (fun i j => flag (pay j i))
  rw [add,add,Dye.const,flip] at v
  omega
end Bridge.Clean.Sampling
