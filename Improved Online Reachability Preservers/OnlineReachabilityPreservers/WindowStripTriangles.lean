import OnlineReachabilityPreservers.WindowStripFamily
import OnlineReachabilityPreservers.HalfSixRowScores

/-! Every transitive triangle ends at a terminal. Its direct step
comes from the low position and its last step from the high one. -/
set_option autoImplicit false
noncomputable section
namespace OnlineReachabilityPreservers.WindowStrip.Pattern
open Layout
open scoped Classical
variable {N t d : ℕ} [NeZero d] [Nontrivial (ZMod d)] {p : Pattern N t}
local notation "Before" => SourceAudit.BeforeIn

variable {i r s : p.Index d} {x y z : Vertex N t d}

theorem last_step {e : p.Port d} (h : Before p.family (.inr e) x y) :
    x = .inl (p.start e) ∧ y = .inr (p.finish e) := by
  cases p.link _ _ _ h
  exact ⟨rfl,rfl⟩

theorem triangle (ir : i ≠ r) (is : i ≠ s)
    (xy : Before p.family i x y) (xz : Before p.family r x z) (yz : Before p.family s y z) :
    ∃ e f : p.Port d, r = .inr e ∧ s = .inr f ∧ e.1 = f.1 ∧
      e.2.1 = false ∧ f.2.1 = true ∧ x = .inl (p.start e) ∧ y = .inl (p.start f) := by
  have rs : r ≠ s := by
    rintro rfl
    exact listBefore_ne xy (linear ir xy.1 xz.1 xy.2.1 yz.1)
  let b := threeListBridge is ir.symm rs xy yz xz
  obtain ⟨e,f,a,c,ne⟩ := precedence (b.mapPaths id Function.injective_id p.link) (by decide)
  change r = .inr e at a
  change s = .inr f at c
  subst r s
  obtain ⟨ex,ez⟩ := last_step xz
  obtain ⟨fy,fz⟩ := last_step yz
  have eq : e.1 = f.1 := congrArg Prod.fst (Sum.inr.inj (ez.symm.trans fz))
  have order : e.2.1 = false ∧ f.2.1 = true := by
    cases u : e.2.1 <;> cases v : f.2.1 <;> rw [u,v] at ne <;>
      first | exact (ne (by decide)).elim | exact ⟨rfl,rfl⟩
  exact ⟨e,f,rfl,rfl,eq,order.1,order.2,ex,fy⟩

theorem safe (p : Pattern N t) (i : p.Index d) (z : Vertex N t d) (b : p.Index d) :
    ¬ SharedDeparture p.family i z b := by
  rintro ⟨c,r,x,y,u,w,ib,_,ir,_,yz,zu,ux,yw,zw,_⟩
  obtain ⟨e,f,_,rfl,_⟩ := triangle ir ib yz yw zw
  have endU := (last_step zu).2
  have old := (p.link _ _ _ ux).left
  rw [endU] at old
  contradiction

theorem no_first {g : Copy N d} {x y : Vtx N d} {z : Vertex N t d}
    (ir : Sum.inl (.inl g) ≠ r) (is : Sum.inl (.inl g) ≠ s)
    (xy : Before p.family (.inl (.inl g)) (.inl x) (.inl y))
    (zx : Before p.family r z (.inl x)) (zy : Before p.family s z (.inl y)) : False := by
  have rs : r ≠ s := by
    rintro rfl
    exact listBefore_ne xy (linear ir xy.1 zx.2.1 xy.2.1 zy.2.1)
  obtain ⟨_,_,_,h,_⟩ := triangle rs ir.symm zx zy xy
  contradiction

end OnlineReachabilityPreservers.WindowStrip.Pattern
