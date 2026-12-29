import SubsetFT.LastOutside
namespace SubsetFT.Outgoing
open Rect Unlabelled Directed
variable {n d m : Nat} {G H : Rel n} {u v r s x t : Fin n} {R S U : Hit.V n}
open Review Select Scale Std
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {w : Cost n A}
variable {a : A} {l : Hit.V n} {p : Fin n → Fin n}

/-- Lines 917–927. For this actual replacement list take its last
vertex outside the original source subtree. Use the incoming tree for
the suffix. Both pieces attain their original distances even with ties. -/
theorem lastConnector (dag : DAG G) (offset : ∃ c, Nonnegative G (adjust G c w))
    (out : Out G (tree G p) w s) (back : InTree G H w t)
    (ns : s ≠ x) (xt : Below G w s p x t)
    (q : route (cut G (.vertex x)) w t s l a) (opt : Best (cut G (.vertex x)) w s t a) :
    ∃ y z b c left right,
      l = left ++ z::right ∧ ¬Below G w s p x y ∧
      (∀ i, i ∈ z::right → Below G w s p x i) ∧
      route (cut G (.vertex x)) w y s left b ∧ cut G (.vertex x) y z ∧
      route (cut G (.vertex x)) w t z right c ∧ a = b+w y z+c ∧
      Walk (cut (tree G p) (.vertex x)) w s y b ∧ Best G w s y b ∧
      (∀ l' d, route G w t z l' d → x ∉ z::l' ∧ route (cut G (.vertex x)) w t z l' d) ∧
      Walk (cut H (.vertex x)) w z t c ∧ Best G w z t c := by
  have outside : ¬Below G w s p x s := by
    rintro ⟨_,_,k,r,_⟩
    exact ns (anti dag (reach k.1) (reach (r.mono out.1)))
  obtain ⟨y,z,b,c,left,right,eq,no,inside,beg,e,tail,price⟩ :=
    splitLast (Below G w s p x) outside xt q
  have lcut := list_to_walk beg
  have rcut := list_to_walk tail
  obtain ⟨_,_,_,xz,_⟩ := inside z List.mem_cons_self
  have after : After G x z := ⟨reach (xz.mono out.1),Ne.symm e.2.2⟩
  obtain ⟨i,bi,treeIn⟩ := outsideVia dag offset out no (lcut.mono (cutSub _ _))
  obtain ⟨j,bj⟩ := existsBest dag (fun _ _ e => e) offset (rcut.mono (cutSub _ _))
  have treeOut := survives dag after back.1 (back.2 bj)
  have lp := treeIn.mono (G := cut G (.vertex x)) (fun _ _ g => ⟨out.1 g.1,g.2⟩)
  have rp := treeOut.mono (G := cut G (.vertex x)) (fun _ _ g => ⟨back.1 g.1,g.2⟩)
  have ib : i = b := by
    apply le_antisymm (bi.2 (lcut.mono (cutSub _ _)))
    have h := opt.2 ((lp.step e).append rcut)
    rw [price] at h
    exact (shift _ _ _).mp ((shift _ _ _).mp h)
  have jc : j = c := by
    apply le_antisymm (bj.2 (rcut.mono (cutSub _ _)))
    have h := opt.2 ((lcut.step e).append rp)
    rw [price] at h
    exact leftShift.mp h
  subst i j
  exact ⟨y,z,b,c,left,right,eq,no,inside,beg,e,tail,price,treeIn,bi,
    fun _ _ r => Unlabelled.suffix dag after r,treeOut,bj⟩
end SubsetFT.Outgoing
