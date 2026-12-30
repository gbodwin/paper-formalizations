import Branches
set_option autoImplicit false
namespace Bridge.Clean.Time.Nest.Scale.Iter
open Dye
variable {P V : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {k b h : Nat} {q a t r c i j w : P}
  {x y z u v X Y : V} {F : Levels s E A b h}
variable {d : Nat}
variable {l : List P} {n m N B : Nat}

theorem sweep (L : Law E A s k) (hk : 4 ≤ k)
    (M : joint s q j Y) (J : bracket s E q j Y u v)
    (p : Reach F q a n r) (nr : n ≤ N) (rj : A r j)
    (entry : Touch s E q a Y l) (start : Pen s E q a u v)
    (nd : (q::a::l).Nodup) (qa : A q a) (prior : ∀ i ∈ l, A i j)
    (old : ∀ i ∈ l, A i a ∨ Shield F q j u v N i)
    (lim : l.length+n+3 ≤ k) : Pen s E q r u v := by
  induction n generalizing a l with
  | zero => cases p; exact start
  | succ n ih =>
    obtain ⟨t,x,e,rest⟩ := p.split
    have tj := rest.prior L.ord rj
    have at' := e.1.2.1
    have qt := L.ord.trans _ _ _ qa at'
    have aj := L.ord.trans _ _ _ at' tj
    have qj := L.ord.trans _ _ _ qt tj
    by_cases m : t ∈ l
    · rcases old t m with ta|safe
      · exact False.elim (L.ord.irr t (L.ord.trans _ _ _ ta at'))
      exact safe _ _ rest (by omega) rj
    have nd' : (q::t::a::l).Nodup := by
      simp only [List.nodup_cons,List.mem_cons,not_or] at nd ⊢
      exact ⟨⟨distinct L qt,nd.1⟩,⟨(distinct L at').symm,m⟩,nd.2⟩
    have pen' : Pen s E q t u v := by
      rcases entry with g|⟨rfl,h⟩
      · exact propagate L (by omega) e.1 g qj M J
          (by simp [qj,tj,aj]; exact prior) nd' (by omega) (start x e.1.2.2.1)
      obtain ⟨d,w,C,_⟩ := e.1.2.2.2.2.2
      exact fun _ z => across L hk qa at' tj e.1.2.2.1 h e.1.2.2.2.1 M ⟨d,w,C⟩ J z
    refine ih rest (by omega) (.inl (stride L (by omega) e.1 entry)) pen' ?_ qt ?_ ?_ (by simp; omega)
    · have aux : (q::t::a::l).Nodup := nd'
      simp only [List.nodup_cons,List.mem_cons,not_or,List.nodup_append,List.mem_append,
        List.nodup_nil,List.not_mem_nil] at aux ⊢
      refine ⟨⟨aux.1.1,aux.1.2.2,aux.1.2.1,id⟩,⟨aux.2.1.2,aux.2.1.1,id⟩,aux.2.2.2,
        by simp,?_⟩
      intro i mi w mw eq
      subst i
      rw [mw.resolve_right id] at mi
      exact aux.2.2.1 mi
    · intro i mi
      rcases List.mem_append.mp mi with z|z
      · exact prior i z
      rw [List.mem_singleton.mp z]; exact aj
    intro i mi
    rcases List.mem_append.mp mi with z|z
    · exact (old i z).imp_left fun f => L.ord.trans _ _ _ f at'
    rw [List.mem_singleton.mp z]; exact .inl at'

theorem protect (L : Law E A s k) (hk : 4 ≤ k)
    (M : joint s q j Y) (J : bracket s E q j Y u v)
    (entry : Touch s E q a Y l) (start : Pen s E q a u v)
    (tr : Trail A q j a l) (safe : ∀ i ∈ l, Shield F q j u v N i)
    (lim : l.length+N+3 ≤ k) : Shield F q j u v N a := by
  intro n r p nr rj
  obtain ⟨nd,h,qa,_⟩ := tr
  apply sweep L hk M J p nr rj entry start _ qa (fun _ w => (h _ w).2)
    (fun i w => .inr (safe i w)) (by omega)
  simp only [List.nodup_cons,List.mem_cons,not_or]
  exact ⟨⟨distinct L qa,fun m => L.ord.irr q (L.ord.trans _ _ _ qa (h _ m).1)⟩,
    fun m => L.ord.irr a (h _ m).1,nd⟩

end Bridge.Clean.Time.Nest.Scale.Iter
