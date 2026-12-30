import DPRoutes
set_option autoImplicit false
namespace Bridge.Clean.Distance
open scoped Classical
variable {V R : Type} {G H D : List (V × V)} {x y z a b : V} {i j k n p T : Nat}
  {l m u v w : List (V × V)} {e d q : V × V}
variable {C : Costs V}

variable {S B : List (V × V)} {h : Nat}

theorem failed (a : ¬ Built C G B d) : ∃ m, Min C G d.1 d.2 m := by
  apply Classical.byContradiction
  intro i
  exact a (fun l p => False.elim (i ⟨l,p⟩))

theorem next (C : Costs V) (G B S : List (V × V)) :
    (∀ d∈S, Built C G B d) ∨
    ∃ d∈S, ¬Built C G B d ∧ ∃ l, Min C G d.1 d.2 l ∧
      ∀ e∈S, ¬Built C G B e → ∀ m, Min C G e.1 e.2 m → C.le l m := by
  induction S with
  | nil => exact .inl (by simp)
  | cons e S ih =>
    rcases ih with all|⟨d,i,j,l,a,b⟩
    · by_cases u : Built C G B e
      · exact .inl (by simp [u];exact fun _ _ => all _)
      obtain ⟨m,p⟩ := failed u
      refine .inr ⟨e,by simp,u,m,p,?_⟩
      intro x y g t q
      rcases List.mem_cons.mp y with rfl|w
      · exact p.2 _ q.1
      exact False.elim (g (all _ w))
    by_cases u : ∀ m, Min C G e.1 e.2 m → ¬ Built C G B e → C.le l m
    · refine .inr ⟨d,List.mem_cons_of_mem _ i,j,l,a,?_⟩
      intro x y g t q
      rcases List.mem_cons.mp y with rfl|w
      · exact u _ q g
      exact b _ w g _ q
    have v : ∃ m, Min C G e.1 e.2 m ∧ ¬Built C G B e ∧ C.le m l := by
      apply Classical.byContradiction; intro bad
      exact u (fun m p g => (C.total l m).resolve_right (fun f => bad ⟨m,p,g,f⟩))
    obtain ⟨m,p,g,f⟩ := v
    refine .inr ⟨e,by simp,g,m,p,?_⟩
    intro x y z t q
    rcases List.mem_cons.mp y with rfl|w
    · exact p.2 _ q.1
    exact C.trans f (b _ w z _ q)

theorem addOne (a : Min C G d.1 d.2 l) (b : ∀ e∈S, ¬Built C G B e →
    ∀ m, Min C G e.1 e.2 m → C.le l m) (pos : Positive C G) (hop : Hopset C G S h) :
    ∃ w, w ⊆ G ∧ w.length ≤ h+1 ∧ Built C G (w++B) d := by
  suffices ∃ w m, w ⊆ G ∧ w.length ≤ h+1 ∧ Path (w++B) d.1 d.2 m ∧ C.le m l by
    obtain ⟨w,m,i,j,k,r⟩ := this
    exact ⟨w,i,j,fun _ p => ⟨m,k,C.trans r (a.2 _ p.1)⟩⟩
  obtain ⟨x,y⟩ := d
  change Min C G x y l at a
  change ∃ w m, w ⊆ G ∧ w.length ≤ h+1 ∧ Path (w++B) x y m ∧ C.le m l
  cases a.1 with
  | nil => exact ⟨[],[],by simp,by simp,.nil _,C.refl _⟩
  | @step x z y l i j =>
    obtain ⟨m,k,r,t,s⟩ := hop j
    have fit : ∀ e∈S, ∀ v, Min C G e.1 e.2 v → C.le v m → Built C G B e := by
      intro e f v g lt
      apply Classical.byContradiction
      intro bad
      have u := C.trans (b e f bad v g) (C.trans lt (r.2 l j))
      exact pos _ i (Costs.plusCancel (m:=l) u)
    obtain ⟨w,v,subw,c,p,q⟩ := t.expand pos fit
    exact ⟨(x,z)::w,(x,z)::v,List.cons_subset.mpr ⟨i,subw⟩,Nat.succ_le_succ
      (Nat.le_trans c s),.step (by simp) (p.change (fun _ j =>
        List.mem_cons_of_mem _ (p.subset j))),Costs.plus (C.refl [(x,z)]) (C.trans q (r.2 _ j))⟩

end Bridge.Clean.Distance
