import BackYield
set_option autoImplicit false
namespace Bridge.Clean.Hop.Reverse
open Dye Core Time.Nest.Scale
variable {P V X : Type} {s t : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p H k L B T w : Nat}
  {R : V → V → Prop} {f : P → V → Nat} {r q : P} {x y z : V} {l : List P}


open scoped Classical

def Line (E : Edge P V) (R : V → V → Prop) (t : Rows P V) (r : P) :=
  (∀ z ∈ t, z.1=r) ∧ ∀ ⦃x y⦄, inc t r x → inc t r y → E r x y → R x y

def Short (E : Edge P V) (R : V → V → Prop) (s : Rows P V) (L : Nat) :=
  ∀ t : Rows P V, t.Sublist s → ∀ r, Line E R t r → t.length < L

noncomputable def minus (s t : Rows P V) := select s (fun z => z ∉ t)

theorem remain (nd : s.Nodup) (ts : t.Sublist s) :
    t.length + (minus s t).length = s.length := by
  have e : count s (fun z => z ∈ t) = t.length := by
    apply Nat.le_antisymm
    · exact (sub.nodup nd).length_le_of_subset (fun _ m => (sel.mp m).2)
    exact (ts.nodup nd).length_le_of_subset (fun _ m => sel.mpr ⟨ts.subset m,m⟩)
  rw [← e]; exact part _ _

theorem augment {u : Rows P V} (h : Line E R t r)
    (g : Chains E R (minus (minus s t) u) k) :
    Chains E R (minus s u) (k+1) := by
  obtain ⟨f,a,b,use,fit⟩ := g
  let j := fun (q : P) (x : V) => if (q,x) ∈ t then 0 else f q x+1
  let lift := fun z : P × Nat => (z.1,z.2+1)
  have inside : ∀ z ∈ minus s u, z ∉ t → z ∈ minus (minus s t) u := by
    intro z m n
    obtain ⟨p,off⟩ := sel.mp m
    exact sel.mpr ⟨sel.mpr ⟨p,n⟩,off⟩
  refine ⟨j,(r,0)::a.map lift,by simp; omega,?_,?_⟩
  · rintro ⟨q,x⟩ m
    by_cases l : (q,x) ∈ t
    · exact List.mem_cons.mpr (.inl (Prod.ext (h.1 _ l) (by simp [branch,j,l])))
    exact List.mem_cons.mpr (.inr (List.mem_map.mpr
      ⟨_,use _ (inside _ m l),by simp [lift,branch,j,l]⟩))
  intro q x y e eq
  by_cases a : (q,x) ∈ t <;> by_cases b : (q,y) ∈ t <;> simp [j,a,b] at eq
  · have g : q=r := h.1 _ a
    subst q; exact h.2 a b e.1
  exact fit ⟨e.1,inside _ e.2.1 a,inside _ e.2.2 b⟩ eq

theorem sweep {s : Rows P V} (nd : s.Nodup) (E : Edge P V) (R : V → V → Prop) (pos : 0<L) :
    ∃ (u : Rows P V) (k : Nat), u.Sublist s ∧ Short E R u L ∧
      k*L+u.length ≤ s.length ∧ Chains E R (minus s u) k := by
  by_cases small : Short E R s L
  · refine ⟨s,0,List.Sublist.refl _,small,by simp,fun _ _ => 0,[],by simp,?_,?_⟩
    · intro z m; exact False.elim ((sel.mp m).2 (sel.mp m).1)
    intro r x y e _
    exact False.elim ((sel.mp e.2.1).2 (sel.mp e.2.1).1)
  have ex : ∃ (t : Rows P V) (r : P), t.Sublist s ∧ Line E R t r ∧ L ≤ t.length := by
    apply Classical.byContradiction
    intro no; exact small (fun t h r e => Nat.lt_of_not_ge (fun l => no ⟨t,r,h,e,l⟩))
  obtain ⟨t,r,ts,h,le⟩ := ex
  have cost := remain nd ts
  obtain ⟨u,k,us,a,b,c⟩ := sweep (s := minus s t) (sub.nodup nd) E R pos
  exact ⟨u,k+1,us.trans sub,a,by rw [Nat.succ_mul]; omega,augment h c⟩
termination_by s.length
decreasing_by omega

end Bridge.Clean.Hop.Reverse
