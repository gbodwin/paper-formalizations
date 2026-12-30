import DPSize
set_option autoImplicit false
namespace Bridge.Clean.Distance
open scoped Classical
variable {V R : Type} {G H D : List (V × V)} {x y z a b : V} {i j k n p T : Nat}
  {l m u v w : List (V × V)} {e d q : V × V}
variable {C : Costs V}

def Keeps (C : Costs V) (G H D : List (V × V)) :=
  ∀ d∈D, ∀ l, Min C G d.1 d.2 l → ∃ m, Path H d.1 d.2 m ∧ C.le m l

theorem Keeps.short (s : Keeps C G H D) (subg : H ⊆ G)
    (a : d∈D) (p : Min C G d.1 d.2 l) :
    ∃ m, Best C H d.1 d.2 m ∧ C.le m l := by
  obtain ⟨u,b,c⟩ := s _ a _ p
  have g : Min C H d.1 d.2 u :=
    ⟨b,fun _ w => C.trans c (p.2 _ (w.change (fun _ i => subg (w.subset i))))⟩
  obtain ⟨m,h⟩ := chooseBest g
  exact ⟨_,h,C.trans (h.1.2 _ b) c⟩

theorem prune (C : Costs V) (G D : List (V × V)) :
    ∃ H f, H.Sublist G ∧ Keeps C G H D ∧ Owned C H D f := by
  obtain ⟨_,⟨H,h,s,rfl⟩,b⟩ := leastSize
    (fun k => ∃ H, H.Sublist G ∧ Keeps C G H D ∧ H.length=k)
    G.length ⟨G,.refl _,fun _ _ _ p => ⟨_,p.1,C.refl _⟩,rfl⟩
  have owners : ∀ e, ∃ d, e∈H → d∈D ∧ Need C H d e := by
    intro e
    by_cases i : e∈H
    · apply Classical.byContradiction; intro bad
      let K := select H (fun x => x≠e)
      have lt : K.length < H.length :=
        List.length_filter_lt_length_iff_exists.mpr ⟨e,i,by simp⟩
      apply Nat.not_le_of_lt lt
      refine b _ ⟨K,sub.trans h,?_,rfl⟩
      intro d a l p
      obtain ⟨m,j,le⟩ := s.short h.subset a p
      have avoid : ∃ u, Best C H d.1 d.2 u ∧ e∉u := by
        apply Classical.byContradiction; intro no
        exact bad ⟨d,fun _ => ⟨a,⟨m,j⟩,fun u t =>
          Classical.byContradiction (fun ne => no ⟨u,t,ne⟩)⟩⟩
      obtain ⟨u,t,r⟩ := avoid
      exact ⟨u,t.1.1.change (fun x f => sel.mpr ⟨t.1.1.subset f,
        fun eq => r (eq ▸ f)⟩),C.trans (t.1.2 _ j.1.1) le⟩
    exact ⟨e,fun m => False.elim (i m)⟩
  exact ⟨H,fun e => (owners e).choose,h,s,fun e => (owners e).choose_spec⟩

theorem bound {vs : List V} {o : Bool} {A : V × V → V × V → Prop}
    (C : Costs V) (h : G.Nodup) (g : D.Nodup) (v : vs.Nodup)
    (i : Within G vs) (j : Within D vs) (a : Mode o A)
    (max : Maximum o vs.length D.length 2 T) :
    ∃ H, H.Sublist G ∧ Keeps C G H D ∧ H.length+D.length ≤ T := by
  obtain ⟨H,f,m,s,b⟩ := prune C G D
  exact ⟨H,m,s,max.2 _ (b.size (m.nodup h) g v (fun e w => i e (m.subset w)) j a)⟩

end Bridge.Clean.Distance
