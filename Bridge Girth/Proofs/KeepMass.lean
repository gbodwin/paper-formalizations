import PolyBoard
set_option autoImplicit false
namespace Bridge.Clean.Budget
open Wing.Option FiniteScope
open scoped Classical
variable {P V X Y : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
    {ps : List P} {vs : List V} {n p T k a b : Nat} {o : Bool}

theorem light (s : List X) (l : List Y) (f : X → Y) (nd : l.Nodup) (p : 0<l.length) :
    ∃ y∈l, l.length*mass s f y≤s.length := by
  apply Classical.byContradiction
  intro no
  have m := minimum s f l (s.length/l.length+1) nd (fun y i => by
    apply Nat.lt_of_not_ge
    intro e
    exact no ⟨y,i,Nat.le_trans (Nat.mul_le_mul_left _ e) (Nat.mul_div_le _ _)⟩)
  exact Nat.not_le_of_gt (Nat.lt_mul_div_succ s.length p) m

theorem keep (s : List X) (l : List Y) (f : X → Y) (nd : l.Nodup) (sub : a≤l.length)
    (has : ∀ x∈s, f x∈l) :
    ∃ t w, List.Sublist t s ∧ List.Sublist w l ∧ w.length=a ∧
    (∀ x∈t, f x∈w) ∧ a*s.length≤l.length*t.length := by
  suffices ∀ n, ∀ (s : List X) (l : List Y), l.length=n → l.Nodup → a≤n →
      (∀ x∈s, f x∈l) → ∃ t w, List.Sublist t s ∧ List.Sublist w l ∧ w.length=a ∧
      (∀ x∈t, f x∈w) ∧ a*s.length≤l.length*t.length from this _ s l rfl nd sub has
  clear nd sub has
  intro n
  induction n with
  | zero =>
    intro s l e _ h z
    exact ⟨s,l,.refl _,.refl _,by omega,z,by rw [show a=l.length by omega];exact Nat.le_refl _⟩
  | succ n ih =>
    intro s l len nd h z
    by_cases eq : a=n+1
    · exact ⟨s,l,.refl _,.refl _,by omega,z,by rw [eq,len];exact Nat.le_refl _⟩
    obtain ⟨y,i,e⟩ := light s l f nd (by omega)
    let t := select s (fun x => f x≠y)
    have len' : (l.erase y).length=n := by rw [List.length_erase_of_mem i];omega
    have z' : ∀ x∈t, f x∈l.erase y :=
      fun x m => nd.mem_erase_iff.mpr ⟨(sel.mp m).2,z x (sel.mp m).1⟩
    obtain ⟨u,v,r,j,k,p,w⟩ := ih t (l.erase y) len' (List.erase_sublist.nodup nd) (by omega) z'
    refine ⟨u,v,r.trans Bridge.Clean.sub,j.trans List.erase_sublist,k,p,?_⟩
    by_cases n0 : n=0
    · rw [show a=0 by omega,Nat.zero_mul];exact Nat.zero_le _
    have part' : mass s f y + t.length=s.length := part s (fun x => f x=y)
    have scale : n*s.length≤l.length*t.length := by
      have j := congrArg (fun m => (n+1)*m) part'
      rw [Nat.mul_add,Nat.succ_mul n s.length] at j
      rw [len] at e ⊢
      omega
    rw [len'] at w
    apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero n0)
    rw [Nat.mul_left_comm n a,Nat.mul_left_comm n l.length]
    apply Nat.le_trans (Nat.mul_le_mul_left a scale)
    rw [Nat.mul_left_comm a l.length]
    exact Nat.mul_le_mul_left _ w
end Bridge.Clean.Budget
