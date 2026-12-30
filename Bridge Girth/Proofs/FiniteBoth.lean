import PolySmall
set_option autoImplicit false
namespace Bridge.Clean.Budget
open Wing.Option FiniteScope
open scoped Classical
variable {P V X Y : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
    {ps : List P} {vs : List V} {n p T k a b : Nat} {o : Bool}

theorem pullback {f : X → Y} {l : List X} (nd : (l.map f).Nodup) : l.Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨h,k⟩ := List.nodup_cons.mp nd
    exact List.nodup_cons.mpr ⟨fun i => h (List.mem_map.mpr ⟨_,i,rfl⟩),ih k⟩

theorem attached (s : List X) (d : s.Nodup) : s.attach.Nodup := by
  apply pullback (f:=Subtype.val)
  simpa using d

theorem inclusion (h : SystemAt false n p k T) : SystemAt true n p k T := by
  obtain ⟨P,V,E,A,s,ps,vs,mo,d,j,rfl,rfl,rfl⟩ := h
  change A=All at mo
  subst A
  let Z := {x // x∈ps}
  let f := fun t : {x // x∈s} => ((⟨t.val.1,d.row _ t.property⟩ : Z),t.val.2)
  let u := s.attach.map f
  let F := fun t : Z => E t.val
  have eq : ∀ (r : Z) x, inc u r x ↔ inc s r.val x := by
    intro r x
    constructor
    · intro i
      obtain ⟨t,_,h⟩ := List.mem_map.mp i
      change (r.val,x)∈s
      exact (show (r.val,x)=t.val from Prod.ext (congrArg Subtype.val (Prod.mk.inj h).1).symm
        (Prod.mk.inj h).2.symm) ▸ t.property
    intro i
    exact List.mem_map.mpr ⟨⟨_,i⟩,List.mem_attach _ _,rfl⟩
  have D : Data F u ps.attach vs := by
    refine ⟨⟨fun {_ _} => d.sys.irr,fun {_ _ _ _} => d.sys.trans,?_,?_⟩,
      mapDistinct (attached s d.nd) ?_,attached ps d.labels,d.vertices,fun _ _ => List.mem_attach _ _,?_⟩
    · intro r x y e
      exact ⟨(eq _ _).mpr (d.sys.support e).1,(eq _ _).mpr (d.sys.support e).2⟩
    · intro r x y h i n
      exact d.sys.total ((eq _ _).mp h) ((eq _ _).mp i) n
    · intro x _ y _ e
      exact Subtype.ext (Prod.ext (congrArg Subtype.val (Prod.mk.inj e).1) (Prod.mk.inj e).2)
    intro z m
    exact d.col _ ((eq _ _).mp m)
  obtain ⟨rank,b⟩ := ranking ps
  let B := fun i l : Z => rank i.val<rank l.val
  have M : Strict B := by
    refine ⟨fun _ => Nat.lt_irrefl _,fun _ _ _ => Nat.lt_trans,?_⟩
    intro x y ne
    have : rank x.val≠rank y.val := fun e => ne (Subtype.ext (b _ x.property _ y.property e))
    unfold B;omega
  refine ⟨_,_,_,B,_,_,_,M,D,?_,rfl,List.length_attach,by simp [u]⟩
  intro r m v e len w
  exact j (r:=r.val) (v:=v) (e:=fun i => (e i).val) len
    ⟨w.pos,w.river,w.step,fun _ _ => trivial,fun i h a => w.diff i h (Subtype.ext a)⟩
end Bridge.Clean.Budget
