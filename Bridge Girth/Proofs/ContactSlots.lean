import DoubleContact
set_option autoImplicit false
namespace Bridge.Clean.Time.Nest.Scale
open Dye
variable {P V : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {k b h : Nat} {q a t r c i j w : P}
  {x y z u v X Y : V} {F : Levels s E A b h}

theorem rankDiff (L : Law E A s k) (hk : 7 ≤ k)
    (m : Move F q a t r x y) (n : Move F q a i j X Y) (rj : A r j) :
    F.rank q r ≠ F.rank q j := by
  obtain ⟨qi,ij,_,p,⟨u,v,B,l,w⟩,_⟩ := n.second
  exact F.separate q r j Y u v (L.ord.trans _ _ _ m.second.1 m.second.2.1)
    rj p B l w (pass L hk m n rj B) ⟨y,m.second.2.2.2.1⟩

theorem slotInj (L : Law E A s k) (hk : 7 ≤ k)
    (m : Move F q a t r x y) (n : Move F q a i j X Y) (eq : F.rank q r = F.rank q j) :
    t=i ∧ x=X ∧ y=Y ∧ r=j := by
  by_cases rj : r=j
  · subst j
    by_cases yy : y=Y
    · subst Y
      by_cases ti : t=i
      · subst i; exact ⟨rfl,uniqueStart L m.first n.first,rfl,rfl⟩
      rcases L.ord.total _ _ ti with d|d
      · exact False.elim (uniqueMid L (by omega) m n d)
      exact False.elim (uniqueMid L (by omega) n m d)
    rcases L.sys.total m.second.2.2.1.1 n.second.2.2.1.1 yy with d|d
    · exact False.elim (uniqueEnd L (by omega) m n d)
    exact False.elim (uniqueEnd L (by omega) n m d)
  rcases L.ord.total _ _ rj with d|d
  · exact False.elim (rankDiff L hk m n d eq)
  exact False.elim (rankDiff L hk n m d eq.symm)

theorem slotCost (L : Law E A s k) (D : Data E s ps vs) (hk : 7 ≤ k) (q a : P) :
    total ps (fun t => total vs (fun x => total vs (fun y =>
      total ps (fun r => flag (Move F q a t r x y))))) ≤ h := by
  simp only [crossSum]
  rw [flags]
  apply Nat.le_trans _ (Nat.le_of_eq (List.length_range (n := h)))
  apply cardMap (f := fun z => F.rank q z.2.2.2)
    (sub.nodup (crossND D.labels (crossND D.vertices (crossND D.vertices D.labels))))
  · rintro ⟨t,x,y,r⟩ m
    have h : Move F q a t r x y := (sel.mp m).2
    exact List.mem_range.mpr (F.low _ _ _ (L.ord.trans _ _ _ h.second.1 h.second.2.1)
      h.second.2.2.2.1)
  rintro ⟨t,x,y,r⟩ m ⟨i,X,Y,j⟩ n eq
  obtain ⟨e,f,g,u⟩ := slotInj L hk (show Move F q a t r x y from (sel.mp m).2)
    (show Move F q a i j X Y from (sel.mp n).2) eq
  exact Prod.ext e (Prod.ext f (Prod.ext g u))

end Bridge.Clean.Time.Nest.Scale
