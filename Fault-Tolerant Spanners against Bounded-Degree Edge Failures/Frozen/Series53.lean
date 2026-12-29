prelude
import Slab53
namespace Grow53
open JointCover Host Fabric Balls
variable {V E : Type} [DecidableEq V] {vs : List V} {b r : Nat}

def batch (phys : E → V × V) (G : List E) (vs : List V) (b r : Nat) :
    Nat → List V → List (List V) × List V
  | 0, _ => ([],[])
  | _+1, [] => ([],[])
  | j+1, x::us =>
    let (c,shell,tail) := slab phys G vs (x::us) x b r
    let (cs,R) := batch phys G vs b r j tail
    (c::cs,shell++R)

theorem batch_ok (phys : E → V × V) (G : List E) (hv : ∀ v, v ∈ vs) (hu : vs.Nodup)
    (hr : 0 < r) (hb : 0 < b) (U : List V) (hs : U.length ≤ b^r) (fuel : Nat) (le : U.length ≤ fuel) :
    ∃ cs : List (List V), ∃ R : List V, batch phys G vs b r fuel U = (cs,R) ∧
      (∀ c ∈ cs, Short phys G (4*r) c) ∧ R.length*b ≤ U.length*(b-1) ∧
      (∀ x ∈ U, x ∈ R ∨ Covers phys G cs x) ∧
      (∀ c ∈ cs, ∀ y ∈ c, ∃ x ∈ U, AtMost phys G 1 (x,y)) ∧
      ∀ v, overlap v cs ≤ 1 := by
  induction fuel generalizing U with
  | zero =>
    have h : U=[] := List.length_eq_zero_iff.mp (by omega)
    subst U
    exact ⟨[],[],rfl,by simp [overlap]⟩
  | succ fuel ih =>
    cases U with
    | nil => exact ⟨[],[],rfl,by simp [overlap]⟩
    | cons x us =>
      obtain ⟨c,shell,tail,eq,good,hl,cost,hcov,near,sub,far⟩ := slab_ok phys G hv hu hr x List.mem_cons_self hs
      obtain ⟨cs,R,eq',good',cost',hcov',near',bound⟩ :=
        ih tail (Nat.le_trans (Nat.le_of_lt hl) hs) (by omega)
      refine ⟨c::cs,shell++R,by simp only [batch,eq,eq'],?_,?_,?_,?_,?_⟩
      · exact List.forall_mem_cons.mpr ⟨good,good'⟩
      · rw [List.length_append,Nat.add_mul]
        rw [Nat.add_mul] at cost
        rw [Nat.mul_sub_left_distrib,Nat.mul_one] at cost'
        have := Nat.le_mul_of_pos_right tail.length hb
        omega
      · intro x hx
        rcases hcov x hx with h|h|h
        · exact .inl (List.mem_append.mpr (.inl h))
        · rcases hcov' x h with h' | ⟨p,hp',hh⟩
          · exact .inl (List.mem_append.mpr (.inr h'))
          · exact .inr ⟨p,List.mem_cons.mpr (.inr hp'),hh⟩
        · obtain ⟨p,hp',hh⟩ := h
          exact .inr ⟨p,by simp [List.mem_singleton.mp hp'],hh⟩
      · refine List.forall_mem_cons.mpr ⟨near,?_⟩
        intro c' hc y hy
        obtain ⟨v,hv',hd⟩ := near' c' hc y hy
        exact ⟨v,sub hv',hd⟩
      · intro v
        unfold overlap
        rw [mcons]
        by_cases h : v ∈ c
        · have none : ∀ c' ∈ cs, v ∉ c' := by
            intro c' hc hv'
            obtain ⟨x,hx,hd⟩ := near' _ hc v hv'
            exact far v h x hx hd
          have he : overlap v cs = 0 := by
            unfold overlap
            rw [list_congr (g := fun _ => 0) (fun c hc => by simp [none c hc]),mconst,Nat.mul_zero]
          simp only [ite_eq_left h]
          exact Nat.le_of_eq (congrArg (fun n => 1+n) he)
        · simpa [h,overlap] using bound v

def series (phys : E → V × V) (G : List E) (vs : List V) (b r : Nat) (U : List V) :
    Nat → List (List V) × List V
  | 0 => ([],U)
  | j+1 =>
    let (cs,R) := series phys G vs b r U j
    let (ds,Q) := batch phys G vs b r R.length R
    (ds++cs,Q)

theorem series_ok (phys : E → V × V) (G : List E) (hv : ∀ v, v ∈ vs) (hu : vs.Nodup)
    (hr : 0 < r) (hb : 0 < b) (U : List V) (hs : U.length ≤ b^r) (t : Nat) :
    ∃ cs : List (List V), ∃ R : List V, series phys G vs b r U t = (cs,R) ∧
      (∀ c ∈ cs, Short phys G (4*r) c) ∧ R.length*b^t ≤ U.length*(b-1)^t ∧
      (∀ x ∈ U, x ∈ R ∨ Covers phys G cs x) ∧ ∀ v, overlap v cs ≤ t := by
  induction t with
  | zero => exact ⟨[],U,rfl,by simp,by simp,fun _ hx => .inl hx,by simp [overlap]⟩
  | succ t ih =>
    obtain ⟨cs,R,eq,hc,hcost,hcover,hv'⟩ := ih
    have hs' : R.length ≤ b^r := by
      apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hb : 0 < b^t)
      exact Nat.le_trans hcost (Nat.mul_le_mul hs (Nat.pow_le_pow_left (Nat.sub_le _ _) _))
    obtain ⟨ds,Q,eq',hd,hc',hcov',_,hw'⟩ := batch_ok phys G hv hu hr hb R hs' _ (Nat.le_refl _)
    refine ⟨ds++cs,Q,by simp only [series,eq,eq'],?_,?_,?_,?_⟩
    · intro c h
      exact (List.mem_append.mp h).elim (hd c) (hc c)
    · rw [Nat.pow_succ,Nat.pow_succ,← Nat.mul_assoc,← Nat.mul_assoc,Nat.mul_right_comm Q.length]
      apply Nat.le_trans (Nat.mul_le_mul_right (b^t) hc')
      rw [Nat.mul_right_comm R.length]
      exact Nat.mul_le_mul_right _ hcost
    · intro x hx
      rcases hcover x hx with h | ⟨c,hc',h'⟩
      · rcases hcov' x h with h'|⟨c,hc',h'⟩
        · exact .inl h'
        · exact .inr ⟨c,List.mem_append.mpr (.inl hc'),h'⟩
      · exact .inr ⟨c,List.mem_append.mpr (.inr hc'),h'⟩
    · intro v
      unfold overlap
      rw [appMass,Nat.add_comm]
      exact Nat.add_le_add (hv' v) (hw' v)
end Grow53
