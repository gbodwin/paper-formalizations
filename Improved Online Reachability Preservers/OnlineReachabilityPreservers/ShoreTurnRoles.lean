import OnlineReachabilityPreservers.ShoreRoles
import OnlineReachabilityPreservers.DiamondUnique

/-! Both ends of the same return give incidence roles. The two
auxiliary comparisons stay inside their respective source blocks. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Shore
open Finset Detour HalfCrossing Comparison LastArc
local notation "Before" => SourceAudit.BeforeIn
variable {n p W h : ℕ} {src rows out : Family n p} {i : Fin p} {x y : Fin n}

def turnRole (src rows : Family n p) (W : ℕ) (rev : Bool) : Role n p :=
  fun i x F G => ∃ v w b c u, (if rev then w else v) = x ∧
    Jump rows i v w b c u ∧ v ∈ rows i ∧ w ∈ rows i ∧ block src W i w < block src W i v ∧
    block src W b v = block src W b u ∧ block src W c u = block src W c w ∧
    b ∉ F ∧ c ∉ F ∧ u ∉ G ∧ (if rev then v else w) ∉ G

theorem Tight.crossing (e : Tight src out W i x y) :
    ∃ w s t v, Corners src out W i w s t v ∧ block src W i w < block src W i v := by
  rcases e.2 with ⟨_,⟨w,t,c⟩,lo,_⟩|⟨_,⟨s,v,c⟩,lo,_⟩
  · refine ⟨w,x,t,y,c,?_⟩
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,eq,_⟩ := c
    rw [eq]
    exact lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.two_pow_pos _)) lo
  refine ⟨y,s,x,v,c,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,eq⟩ := c
  rw [eq]
  exact lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.two_pow_pos _)) lo

theorem turn_realized (ss : ∀ i, (rows i).Nodup) (src : Family n p) (W : ℕ) (rev : Bool) :
    Realized src rows W (turnRole src rows W rev) := by
  intro out sub i x y e
  obtain ⟨w,s,t,v,⟨_,_,b,c,_,u,_,⟨bc,bi,ci,vu,uw⟩,_,_,_,step,step',tv,ws,_,_⟩,gap⟩ :=
    e.crossing
  have mem : (if rev then w else v) ∈ out i := by
    split
    · exact ws.1
    exact tv.2.1
  refine ⟨i,_,mem,?_⟩
  intro F G off avoid
  refine ⟨v,w,b,c,u,rfl,⟨bc,bi,ci,listBefore_of_sublist (ss b) (sub b) vu,
    listBefore_of_sublist (ss c) (sub c) uw⟩,(sub i).subset tv.2.1,(sub i).subset ws.1,
    gap,step.2,step'.2,off b v vu.1 bi,off c w uw.2.1 ci,avoid b u vu.2.1 ?_,?_⟩
  · split
    · exact listBefore_ne uw
    exact (listBefore_ne vu).symm
  have ne : w ≠ v := fun eq => gap.ne (congrArg (block src W i) eq)
  cases rev
  · exact avoid i w ws.1 ne
  exact avoid i v tv.2.1 ne.symm

def Turning (src rows : Family n p) (W h : ℕ) (i : Fin p) (x : Fin n) :=
  ∀ rev, CanPlay (turnRole src rows W rev) h i x

theorem Turning.both (ss : ∀ i, (src i).Nodup) (part : ∀ i, (rows i).Sublist (src i))
    (a : Turning src rows W h i x) (b : Turning src rows W h i y)
    (same : block src W i x = block src W i y) (onX : x ∈ src i) (onY : y ∈ src i) :
    BothTurns src h i x y := by
  constructor
  · intro F G hf hg
    obtain ⟨v,w,j,k,u,eq,⟨jk,ji,ki,vu,uw⟩,_,on,gap,_,_,fj,fk,gu,gw⟩ := b false F G hf hg
    change v = y at eq
    subst v
    refine ⟨j,k,u,w,jk,ji,ki,fj,fk,gu,gw,listBefore_of_sublist (ss j) (part j) vu,
      listBefore_of_sublist (ss k) (part k) uw,(part i).subset on,onX,?_⟩
    exact lt_of_not_ge fun le => gap.not_ge (same.ge.trans (Nat.div_le_div_right le))
  intro F G hf hg
  obtain ⟨v,w,j,k,u,eq,⟨jk,ji,ki,vu,uw⟩,on,_,gap,_,_,fj,fk,gu,gv⟩ := a true F G hf hg
  change w = x at eq
  subst w
  refine ⟨k,j,u,v,jk.symm,ki,ji,fk,fj,gu,gv,listBefore_of_sublist (ss k) (part k) uw,
    listBefore_of_sublist (ss j) (part j) vu,onY,(part i).subset on,?_⟩
  exact lt_of_not_ge fun le => gap.not_ge ((Nat.div_le_div_right le).trans same.ge)

end OnlineReachabilityPreservers.Shore
