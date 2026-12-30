import WingScale
set_option autoImplicit false
namespace Bridge.Clean.Wing
variable {X Y Z : Type} {s : List X} {l : List Y} {r : List Z} {d : Nat}
  {f : X → Y} {g : X → Z}

theorem orderedSubset {e u : List X} (es : e.Sublist s) (us : u.Sublist s)
    (nd : s.Nodup) (eg : e ⊆ u) : e.Sublist u := by
  induction us generalizing e with
  | slnil => exact es
  | @cons l m x h ih =>
    have a := List.nodup_cons.mp nd
    cases es with
    | cons _ f => exact ih f a.2 eg
    | cons_cons _ f => exact False.elim (a.1 (h.subset (eg List.mem_cons_self)))
  | @cons_cons l m x h ih =>
    have a := List.nodup_cons.mp nd
    cases es with
    | cons _ f =>
      exact List.Sublist.cons _ (ih f a.2 (fun y j =>
        (List.mem_cons.mp (eg j)).resolve_left (fun eq => a.1 (eq ▸ f.subset j))))
    | cons_cons _ f =>
      exact List.Sublist.cons_cons _ (ih f a.2 (fun y j =>
        (List.mem_cons.mp (eg (List.mem_cons_of_mem _ j))).resolve_left
          (fun eq => a.1 (eq ▸ f.subset j))))

def critical (ok : List X → Prop) (x : X) (t : List X) :=
  ¬ok t ∧ ok (select t (· ≠ x))

theorem peeled {s : List X} (ok : List X → Prop) (zero : ok []) (nd : s.Nodup)
    (f : X → Y) (g : X → Z) (l : List Y) (r : List Z) (d : Nat) :
    ∃ c u, List.Sublist c s ∧ List.Sublist u s ∧ s.length≤c.length+u.length ∧
      (∀ x∈c, Rich (critical ok) f g l r d c x) ∧
      ∃ a : X → List Y, ∃ b : X → List Z,
        (∀ x∈u, f x∉a x ∧ g x∉b x ∧ a x ⊆ l ∧ b x ⊆ r ∧
          (a x).length≤d ∧ (b x).length≤d) ∧
        ∀ t, List.Sublist t u → (∀ x∈t, ∀ z∈t, f z∉a x ∧ g z∉b x) → ok t := by
  classical
  by_cases core : ∀ x∈s, Rich (critical ok) f g l r d s x
  · refine ⟨s,[],List.Sublist.refl _,List.nil_sublist _,by simp,core,fun _ => [],fun _ => [],
      by simp,?_⟩
    intro t subT _
    have eq : t=[] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero subT.length_le)
    rwa [eq]
  obtain ⟨x,m,h⟩ := Classical.not_forall.mp core |>.imp (fun _ p => Classical.not_imp.mp p)
  obtain ⟨a,b,i,j,k,v,p,q,no⟩ : ∃ a : List Y, ∃ b : List Z, f x∉a ∧ g x∉b ∧ a⊆l ∧ b⊆r ∧
      a.length≤d ∧ b.length≤d ∧ ¬ ∃ t, List.Sublist t s ∧ critical ok x t ∧
        ∀ z∈t, f z∉a ∧ g z∉b := by
    apply Classical.byContradiction
    intro fail
    exact h (fun a b i j k v p q => Classical.byContradiction
      (fun u => fail ⟨a,b,i,j,k,v,p,q,u⟩))
  let tail := select s (· ≠ x)
  have ts : tail.Sublist s := sub
  have lt : tail.length<s.length := by
    have z := part s (· ≠ x)
    have u : 0<count s (fun y => ¬ y≠x) :=
      List.length_pos_of_mem (sel.mpr ⟨m,by simp⟩)
    unfold tail; unfold count at *;omega
  obtain ⟨c,u,ct,ut,len,gc,A,B,fit,good⟩ := peeled ok zero (ts.nodup nd) f g l r d
  let w := select s (fun z => z=x ∨ z∈u)
  have xu : x∉u := fun e => (sel.mp (ut.subset e)).2 rfl
  have uw : u ⊆ w := fun _ e => sel.mpr ⟨ts.subset (ut.subset e),.inr e⟩
  have ww : w.Sublist s := sub
  have short : s.length≤tail.length+1 := by
    apply Nat.le_trans (nd.length_le_of_subset (l₂:=x::tail) ?_) (Nat.le_refl _)
    intro z hz
    by_cases e : z=x
    · exact List.mem_cons.mpr (.inl e)
    exact List.mem_cons.mpr (.inr (sel.mpr ⟨hz,e⟩))
  have big := (List.nodup_cons.mpr ⟨xu,ut.nodup (ts.nodup nd)⟩).length_le_of_subset
    (List.cons_subset.mpr ⟨show x∈w from sel.mpr ⟨m,.inl rfl⟩,uw⟩)
  rw [List.length_cons] at big
  let a' := fun z => if z=x then a else A z
  let b' := fun z => if z=x then b else B z
  refine ⟨c,w,ct.trans ts,ww,by omega,gc,a',b',?_,?_⟩
  · intro z hz
    by_cases eq : z=x
    · subst z;simpa [a',b'] using And.intro i ⟨j,k,v,p,q⟩
    simp only [a',b',ite_eq_right eq];exact fit z ((sel.mp hz).2.resolve_left eq)
  intro t tw avoid
  let e := select t (· ≠ x)
  have eu : e.Sublist u := by
    have eg : e ⊆ u := by
      intro z hz
      exact (sel.mp (tw.subset (sel.mp hz).1)).2.resolve_left (sel.mp hz).2
    have es : e.Sublist s := sub.trans (tw.trans ww)
    have us := ut.trans ts
    exact orderedSubset es us nd eg
  have ge : ok e := by
    apply good _ eu
    intro z hz y hy
    have a0 := avoid z (sel.mp hz).1 y (sel.mp hy).1
    simpa only [a',b',ite_eq_right (sel.mp hz).2] using a0
  by_cases has : x∈t
  · apply Classical.byContradiction
    intro bad
    apply no
    refine ⟨t,tw.trans ww,⟨bad,ge⟩,fun z hz => ?_⟩
    simpa [a',b'] using avoid x has z hz
  have eq : e=t := List.filter_eq_self.mpr (fun z hz => by
    have ne : z≠x := fun eq => has (eq ▸ hz)
    simp [ne])
  rwa [←eq]
termination_by s.length

end Bridge.Clean.Wing
