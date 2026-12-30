import Component
set_option autoImplicit false
namespace Bridge.Clean.Hop.Core
open Time.Nest.Scale
variable {P V : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p k T m d H : Nat} {r q a : P} {x y z u v w : V}
  {f : V → V} {l t b : List P} {c g h : List V}
open Cone
variable {X R : Type} {U : Units R}
variable {B : P × V → R} {C : P → V → V → R} {v₀ : P × V → Nat}
variable {M N : P → Prop} {rank : V → Nat}


theorem Same.symm (a : Same E M x y) : Same E M y x := ⟨a.2,a.1⟩

def Distinguish (vs : List V) (rank : V → Nat) :=
  ∀ x ∈ vs, ∀ y ∈ vs, rank x=rank y → x=y

theorem oldPair (a : Same E (old A r) x y) :
    Same E (now A r) x y := a.lift (fun _ h => .inr h)

theorem keepOne (D : Data E s ps vs) (sep : Separated E A) (inj : Distinguish vs rank)
    (a : stays E A vs rank r x) (b : stays E A vs rank r y)
    (ed : E r x y) (m : Same E (now A r) x y) : False := by
  obtain ⟨u,c,i⟩ := a
  obtain ⟨v,d,j⟩ := b
  have eq := inj u i.1 v j.1 (Nat.le_antisymm
    (i.2.2 _ j.1 (m.trans j.2.1)) (j.2.2 _ i.1 (Same.trans m.symm i.2.1)))
  subst v
  obtain ⟨p,q⟩ := D.sys.support ed
  exact D.sys.irr ((oneOld D sep p q (Same.trans c.2.1 d.2.1.symm)) ▸ ed : E r y y)

theorem pays (no : ¬stays E A vs rank r x)
    (a : First E (old A r) vs rank x u) :
    ∃ v ∈ vs, Same E (now A r) u v ∧ rank v < rank u := by
  apply Classical.byContradiction
  intro h; apply no
  refine ⟨u,a,a.1,oldPair a.2.1,?_⟩
  intro v m b
  exact Nat.le_of_not_gt (fun lt => h ⟨v,m,(oldPair a.2.1).symm.trans b,lt⟩)

theorem once (o : Strict A) (h : A r q)
    (no : ¬stays E A vs rank r x) (a : First E (old A r) vs rank x u)
    (b : First E (old A q) vs rank y u) : False := by
  obtain ⟨v,m,g,lt⟩ := pays no a
  have prior := g.lift (N := old A q) (fun i k =>
    k.elim (fun e => e.symm ▸ h) (fun e => o.trans _ _ _ e h))
  exact Nat.not_lt.mpr (b.2.2 _ m (b.2.1.trans prior)) lt

theorem budget (D : Data E s ps vs) (o : Strict A) (sep : Separated E A) (rank : V → Nat) :
    count s (fun z => ¬stays E A vs rank z.1 z.2) ≤ vs.length-1 := by
  let t := select s (fun z => ¬stays E A vs rank z.1 z.2)
  by_cases empty : t=[]
  · change t.length ≤ _; simp [empty]
  obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil t empty
  have m := D.col _ (sel.mp hz).1
  obtain ⟨w,mw,_,_,low⟩ := ends vs rank (List.ne_nil_of_mem m)
  let rest := select vs (fun x => x ≠ w)
  have le : t.length ≤ rest.length := by
    apply Time.Nest.Scale.Iter.byChoice (fun z u => z ∈ t ∧ First E (old A z.1) vs rank z.2 u) (sub.nodup D.nd)
    · intro z h
      obtain ⟨u,a⟩ := firstOld E (old A z.1) rank (D.col z (sel.mp h).1)
      obtain ⟨v,p,_,lt⟩ := pays (sel.mp h).2 a
      exact ⟨u,sel.mpr ⟨a.1,fun eq => Nat.not_lt.mpr (low v p).1 (eq ▸ lt)⟩,h,a⟩
    rintro ⟨r,x⟩ ⟨q,y⟩ u ⟨ha,a⟩ ⟨hb,b⟩
    by_cases eq : r=q
    · subst q
      exact Prod.ext rfl (oneOld D sep (sel.mp ha).1 (sel.mp hb).1 (a.2.1.trans b.2.1.symm))
    rcases o.total _ _ eq with e|e
    · exact False.elim (once o e (sel.mp ha).2 a b)
    exact False.elim (once o e (sel.mp hb).2 b a)
  have drop : rest.length < vs.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨w,mw,by simp⟩
  exact Nat.le_trans le (by omega)

end Bridge.Clean.Hop.Core
