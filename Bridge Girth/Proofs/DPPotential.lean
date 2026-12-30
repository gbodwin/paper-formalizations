import DPHop
set_option autoImplicit false
namespace Bridge.Clean.Distance
open scoped Classical
variable {V R : Type} {G H D : List (V × V)} {x y z a b : V} {i j k n p T : Nat}
  {l m u v w : List (V × V)} {e d q : V × V}
variable {C : Costs V}

variable {s : Scale R} {f : V × V → R}

theorem Owned.stable {a : V × V → V × V} (o : Owned C G D a) : Stable C G := by
  intro x l p
  cases l with
  | nil => exact C.refl _
  | cons e l =>
    cases p with
    | @step x y z m i t =>
      obtain ⟨_,⟨u,w⟩,j⟩ := o _ i
      obtain ⟨r,v,rfl,b,c⟩ := w.1.1.fromEdge (j _ w)
      have g := w.1.2 _ ((b.join (.step i t)).join c)
      exact (C.wrap [] ((x,y)::l) r ((x,y)::v)).mp (by simpa using g)

theorem potential (s : Scale R) (ds : DenseScale s) (f : V × V → R) (a : Stable (prices s f) G) :
    ∃ P : V → R, ∀ e∈G, s.le (P e.2) (s.add (P e.1) (f e)) := by
  have pick : ∀ y, ∃ l, (∃ x, Path G x y l) ∧
      ∀ x u, Path G x y u → (prices s f).le l u := by
    intro y
    let L := select (words G G.length) (fun m => ∃ x, Path G x y m)
    have j : []∈L := sel.mpr ⟨inWords (by simp) (by simp),y,.nil y⟩
    obtain ⟨m,i,r⟩ := cheap (prices s f) L j
    refine ⟨m,(sel.mp i).2,fun x u p => ?_⟩
    obtain ⟨v,b,c,d⟩ := p.trim a
    exact s.trans (r v (sel.mpr ⟨inWords b.subset (c.length_le_of_subset b.subset),_,b⟩)) d
  refine ⟨fun x => cost s f (pick x).choose,?_⟩
  rintro ⟨x,y⟩ i
  obtain ⟨z,b⟩ := (pick x).choose_spec.1
  have le := (pick y).choose_spec.2 _ _ (b.join (.step i (.nil y)))
  change s.le _ (cost s f ((pick x).choose++[(x,y)])) at le
  rw [costJoin] at le
  change s.le _ (s.add _ (s.add (f (x,y)) s.zero)) at le
  rw [ds.comm (f (x,y)) s.zero,s.left] at le
  exact le

end Bridge.Clean.Distance
