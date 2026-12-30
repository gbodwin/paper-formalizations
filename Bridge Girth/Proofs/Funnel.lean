import Sweep
set_option autoImplicit false
namespace Bridge.Clean.Time.Nest.Scale.Iter
open Dye
variable {P V : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {k b h : Nat} {q a t r c i j w : P}
  {x y z u v X Y : V} {F : Levels s E A b h}
variable {d : Nat}
variable {l : List P} {n m N B : Nat}

theorem pull (L : Law E A s k) (hk : 4 ≤ k)
    (M : joint s q j Y) (J : bracket s E q j Y u v)
    (p : Reach F q a m t) (G : Gate s E q t Y l) (mt : joint s q t x)
    (start : Pen s E q t u v) (tr : Trail A q j t l)
    (safe : ∀ i ∈ l, Shield F q j u v N i)
    (lim : l.length+m+N+3 ≤ k) : Shield F q j u v N a := by
  induction p generalizing l x with
  | zero => exact protect L hk M J (opened G mt) start tr safe (by omega)
  | @push t r z m p e ih =>
    have s' : Shield F q j u v N r := protect L hk M J (opened G mt) start tr safe (by omega)
    have g := e.1
    have low : 3 ≤ k := by omega
    refine ih (transfer L low g G) g.2.2.1 ?_ ?_ ?_ (by simp; omega)
    · obtain ⟨d,w,C,_⟩ := g.2.2.2.2.1
      intro i h
      obtain ⟨a,b⟩ := pen L low g C _ h
      exact ⟨L.sys.trans (start _ C.1).1 a,L.sys.trans b (start _ C.2.1).2⟩
    · obtain ⟨nd,h,_,rj⟩ := tr
      refine ⟨?_,?_,g.1,L.ord.trans _ _ _ g.2.1 rj⟩
      · rw [List.nodup_append]
        refine ⟨nd,by simp,?_⟩
        intro i mi w mw eq
        subst i
        rw [List.mem_singleton.mp mw] at mi
        exact L.ord.irr r (h _ mi).1
      intro i mi
      rcases List.mem_append.mp mi with f|f
      · exact ⟨L.ord.trans _ _ _ g.2.1 (h i f).1,(h i f).2⟩
      rw [List.mem_singleton.mp f]; exact ⟨g.2.1,rj⟩
    intro i mi
    rcases List.mem_append.mp mi with f|f
    · exact safe i f
    rw [List.mem_singleton.mp f]; exact s'

theorem funnel (L : Law E A s k) (hk : 4 ≤ k)
    (p : Reach F q a m t) (e : exitAt F Y q t j) (J : bracket s E q j Y u v)
    (w : Reach F q a n r) (rj : A r j) (lim : m+1+n+3 ≤ k) :
    Pen s E q r u v := by
  obtain ⟨g,c,f,cj⟩ := e
  have low : 3 ≤ k := by omega
  have M := g.2.2.2.1
  have qc := L.ord.trans _ _ _ f.1 f.2.1
  have safe : Shield F q j u v n c := by
    obtain ⟨d,w,B,_⟩ := f.2.2.2.2.2
    have inside : Pen s E q c u v := fun _ h =>
      across L hk f.1 f.2.1 cj f.2.2.1 g.2.2.1 f.2.2.2.1 M ⟨d,w,B⟩ J h
    exact protect (F := F) (N := n) L hk M J (l := []) (.inr ⟨rfl,f.2.2.2.1⟩) inside
      ⟨by simp,by simp,qc,cj⟩ (by simp) (by simp; omega)
  have tr : Trail A q j t [c] :=
    ⟨by simp,by simpa using (show A t c ∧ A c j from ⟨f.2.1,cj⟩),g.1,g.2.1⟩
  have z : Shield F q j u v n a :=
    pull L hk M J p (enter L low f) g.2.2.1 (pen L low g J) tr
      (by intro i mi; rw [List.mem_singleton.mp mi]; exact safe) (by simp; omega)
  exact z _ _ w (Nat.le_refl _) rj

end Bridge.Clean.Time.Nest.Scale.Iter
