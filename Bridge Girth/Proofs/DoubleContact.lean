import CorridorStep
set_option autoImplicit false
namespace Bridge.Clean.Time.Nest.Scale
open Dye
variable {P V : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {k b h : Nat} {q a t r c i j w : P}
  {x y z u v X Y : V} {F : Levels s E A b h}

structure Move (F : Levels s E A b h) (q a t r : P) (x y : V) : Prop where
  first : good F x q a t
  second : good F y q t r
  extra : ∃ c, good F y q t c ∧ A c r
  dir : E q x y

theorem sprev (L : Law E A s k) (hk : 3 ≤ k)
    (g : good F x q a t) (m : joint s q t y) (e : E q x y)
    (n : joint s q a z) : E q z y := by
  by_cases f : x=z
  · exact f ▸ e
  rcases L.sys.total g.2.2.1.1 n.1 f with v|v
  · exact right L hk g.1 g.2.1 g.2.2.1 n g.2.2.2.1 m v e
  exact L.sys.trans v e

theorem uniqueMid (L : Law E A s k) (hk : 4 ≤ k)
    (m : Move F q a t r x y) (n : Move F q a i j X y) (ti : A t i) : False := by
  obtain ⟨qa,at',p,d,_,l,g,H,_⟩ := m.first
  obtain ⟨_,_,p',d',⟨u,v,B,_⟩,_⟩ := n.first
  have f := across L hk qa at' ti p p' d d' ⟨l,g,H⟩
    (show bracket s E q i X u y from ⟨B.1,n.second.2.2.1,B.2.2.1,n.dir⟩) m.second.2.2.1
  exact L.sys.irr f.2

theorem uniqueEnd (L : Law E A s k) (hk : 3 ≤ k)
    (m : Move F q a t r x y) (n : Move F q a i r X Y) (yy : E q y Y) : False := by
  have d := sprev L hk m.first m.second.2.2.1 m.dir n.first.2.2.1
  obtain ⟨_,_,_,_,⟨_,w,B,_⟩,_⟩ := n.second
  have C : bracket s E q r Y y w := ⟨m.second.2.2.2.1,B.2.1,yy,B.2.2.2⟩
  have f := pen L hk n.second C X n.first.2.2.2.1
  exact L.sys.irr (L.sys.trans f.1 d)

theorem uniqueStart (L : Law E A s k) (m : good F x q a t) (n : good F X q a t) : x=X :=
  L.third (u := (q,a)) ⟨distinct L m.1,m.2.2.1⟩ ⟨distinct L m.1,n.2.2.1⟩
    (fun h => h.elim (distinct L (L.ord.trans _ _ _ m.1 m.2.1)) (distinct L m.2.1))
    m.2.2.2.1.2 n.2.2.2.1.2

theorem pass (L : Law E A s k) (hk : 7 ≤ k)
    (m : Move F q a t r x y) (n : Move F q a i j X Y) (rj : A r j)
    (B : bracket s E q j Y u v) : Pen s E q r u v := by
  have low : 3 ≤ k := by omega
  have mid : 4 ≤ k := by omega
  have qa := m.first.1
  have at' := m.first.2.1
  have ai := n.first.2.1
  have tr := m.second.2.1
  have qt := m.second.1
  have qi := n.second.1
  have ij := n.second.2.1
  have qj := L.ord.trans _ _ _ qi ij
  obtain ⟨c,g,cj⟩ := n.extra
  have ic := g.2.1
  have out := pen L low n.second B
  have same : ∀ z, good F z q i r → Pen s E q r u v := by
    intro z h
    obtain ⟨l,w,C,_⟩ := h.2.2.2.2.2
    exact fun _ mem => across L mid qi h.2.1 rj h.2.2.1 n.second.2.2.1
      h.2.2.2.1 n.second.2.2.2.1 ⟨l,w,C⟩ B mem
  by_cases ti : t=i
  · subst i; exact same _ m.second
  by_cases ri : r=i
  · subst i; exact out
  by_cases rc : r=c
  · subst c; exact same _ g
  have tc : t ≠ c := by
    intro e; subst c
    obtain ⟨l,w,C,_⟩ := n.first.2.2.2.2.2
    obtain ⟨d,_,H,_⟩ := m.first.2.2.2.2.1
    have z := sprev L low n.first n.second.2.2.1 n.dir m.first.2.2.1
    have D : bracket s E q t x d Y := ⟨H.1,g.2.2.2.1,H.2.2.1,z⟩
    exact L.sys.irr (across L mid qa ai ic n.first.2.2.1 m.first.2.2.1
      n.first.2.2.2.1 m.first.2.2.2.1 ⟨l,w,C⟩ D n.second.2.2.1).2
  have ac := L.ord.trans _ _ _ ai ic
  have ar := L.ord.trans _ _ _ at' tr
  have aj := L.ord.trans _ _ _ ar rj
  have tj := L.ord.trans _ _ _ tr rj
  have nd : [q,r,t,c,i,a].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or]
    have qr := distinct L (L.ord.trans _ _ _ qt tr)
    have qc := distinct L (L.ord.trans _ _ _ qi ic)
    simp [qr,qc,distinct L qa,distinct L qt,distinct L qi,(distinct L tr).symm,
      ri,rc,tc,ti,(distinct L ar).symm,(distinct L at').symm,(distinct L ai).symm,
      (distinct L ac).symm,(distinct L ic).symm]
  have G : Gate s E q a Y [c,i] := transfer L low n.first (enter L low g)
  have d := m.first.2.2.1
  have start : E q u x ∧ E q x v := by
    obtain ⟨l,w,C,_⟩ := n.first.2.2.2.2.1
    have f := pen L low n.first C x d
    exact ⟨L.sys.trans (out _ C.1).1 f.1,L.sys.trans f.2 (out _ C.2.1).2⟩
  have S : Access s E q a Y [c,i] := by
    obtain ⟨l,w,f,h,z⟩ := G
    exact ⟨l,w,x,f,h,d,z _ d⟩
  have f := propagate L low m.first S qj n.second.2.2.2.1 B
    (by simp [qj,tj,aj,cj,ij])
    (by simp at nd ⊢; grind) (by simp; omega) start
  exact propagate L low m.second (advance L m.first G) qj n.second.2.2.2.1 B
    (by simp [qj,rj,tj,cj,ij,aj]) nd (by simpa) (f _ m.second.2.2.1)

end Bridge.Clean.Time.Nest.Scale
