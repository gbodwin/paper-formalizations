import Unlayered.ZeroResidual
import Unlayered.RoundDetours
namespace Unlayered.NegativeMove
open Grid Product SimpleGraph Inner Unlayered.Pairwise Moves
noncomputable section
variable {C : Config} {a : C.Demand} {g : ℕ} (M : C.MoveCosts a g)

def Witness := ∃ (u v : C.Node) (p : C.product.Walk u v), p.IsPath ∧ IsMove C.Mark p ∧
    C.StripeMove a u v p.edges true ∧ M.delta u v p.edges < 0 ∧ 0 ≤ M.debit u v p.edges

theorem negative_piece {u v : C.Node} {p : C.product.Walk u v} {L}
    (h : C.Decomposed p L) (hp : p.IsPath) (hd : M.delta u v p.edges < 0) : Witness M := by
  induction h with
  | stop => simp [Config.MoveCosts.delta] at hd
  | @step s t z p q L hm hk _ ih =>
    by_cases he : M.delta s z p.edges < 0
    · rcases C.split a hk with hq|hc
      · have hn := M.quiet hm.2.1 hq
        rcases hq with hq|hq
        · obtain ⟨o,⟨i,rfl⟩,⟨j,rfl⟩,_⟩ := hq
          simp [Config.MoveCosts.delta,Config.MoveCosts.D,Config.inside] at he
          exact (he.not_ge (Nat.cast_nonneg _)).elim
        obtain ⟨_,hgood⟩ := hn
        exact ⟨_,_,p,hp.of_append_left,hm,hq,he,M.nonnegative hgood⟩
      · have hh := M.costly hm.1 hm.2.1 hc
        have hs : 2*(M.Φ s - M.Φ z) ≤ g := by
          obtain ⟨o,i,hs,hi⟩ := hm.1
          obtain ⟨o',j,hz,hj⟩ := hm.2.1
          rw [hs,hz]
          exact M.span j i hj hi
        unfold Config.MoveCosts.debit at hh
        linarith only [he,hh,hs]
    apply ih hp.of_append_right
    rw [Walk.edges_append] at hd
    unfold Config.MoveCosts.delta at *
    rw [List.length_append,Nat.cast_add] at hd
    linarith only [hd,le_of_not_gt he]

theorem cheap_start (u v : C.Node) (hu : C.Mark u) (hv : C.Mark v)
    (p : C.product.Walk u v) (h : (p.length:ℝ) < M.D v - M.D u) : Witness M := by
  obtain ⟨q,hq⟩ := p.reachable.exists_walk_length_eq_dist
  have hp := Walk.isPath_of_length_eq_dist q hq
  obtain ⟨_,hc,_⟩ := decompose q hu hv hp
  apply negative_piece M (C.type_cut hc hp) hp
  rw [Config.MoveCosts.delta,Walk.length_edges,hq]
  exact sub_neg.mpr ((Nat.cast_le.mpr (dist_le p)).trans_lt h)

theorem collision (P : Param) :
    ∃ a b : P.Idx, target P.hi a = target P.hi b ∧ len P.hi b < len P.hi a := by
  have hc : 16 ≤ (P.c:ℤ) := by exact_mod_cast P.large
  have hl : 0 < (P.L:ℤ) := by exact_mod_cast P.lp
  have hr : 2*(P.c:ℤ) ≤ P.r := by
    rw [Param.r,Nat.cast_pow]
    linarith [radius (by omega : 2 ≤ (P.c:ℤ)),sq_nonneg (P.c:ℤ)]
  have hm : (P.h:ℤ) = 4*(P.c:ℤ)^2*P.L+2*(P.c:ℤ)^2 := by unfold Param.h;push_cast;rfl
  have hh : 2 ≤ (P.h:ℤ) := by nlinarith [mul_nonneg (sq_nonneg (P.c:ℤ)) hl.le]
  obtain ⟨u,hx,hy⟩ := cell (w := P.w) (h := P.h) (a := 1) (b := 1) le_rfl
    (by have := P.wp;omega) le_rfl (by omega)
  have hi : Valid P.c 1 := ⟨le_rfl,by omega⟩
  let a : P.Idx := ZeroResidual.ray u (c := P.c) (show Start P.r u by unfold Start;omega) 1 hi
  have hax : a.2.val.1 = (P.r:ℤ) - P.c + 1 := by simp [a,ZeroResidual.ray,Param.r,X]
  have hd := P.displacement a
  rw [hax] at hd
  have ha : (P.L:ℤ) < len P.hi a := by
    apply lt_of_mul_lt_mul_right _ (by omega : 0 ≤ (P.r:ℤ)-P.c+1)
    nlinarith only [hd,mul_pos hl (show (0:ℤ) < P.c-1 by omega)]
  have hu : (len P.hi a:ℤ) ≤ 2*P.L := by
    apply Int.le_of_mul_le_mul_right _ (by omega : (0:ℤ) < P.r)
    linarith only [hd,mul_le_mul_of_nonneg_left hr (Int.natCast_nonneg (len P.hi a)),Int.natCast_nonneg (len P.hi a)]
  let y' := 1+(len P.hi a:ℤ)*Y P.c 1-(P.L:ℤ)*Y P.c P.c
  have h₁ : Y P.c P.c ≤ Y P.c 1 := by nlinarith [twiceY P.c P.c,twiceY P.c 1]
  have hn := (Y_bounds (show Valid P.c P.c from ⟨by omega,le_rfl⟩)).1
  have h₂ : 1 ≤ y' := by
    unfold y'
    linarith only [mul_le_mul ha.le h₁ hn (Int.natCast_nonneg (len P.hi a))]
  have h₃ : 2*y' ≤ P.h := by
    unfold y'
    linarith only [hm,mul_le_mul hu (Y_bounds hi).2 (Y_bounds hi).1 (by omega),
      mul_nonneg hl.le hn,show 1 ≤ (P.c:ℤ)^2 by nlinarith]
  obtain ⟨v,vx,vy⟩ := cell (w := P.w) (h := P.h) (a := 1) (b := y') le_rfl
    (by have := P.wp;omega) h₂ (by omega)
  let b : P.Idx := ZeroResidual.ray v (c := P.c) (show Start P.r v by unfold Start;omega) P.c ⟨by omega,le_rfl⟩
  have hbx : b.2.val.1 = (P.r:ℤ) := by simp [b,ZeroResidual.ray,Param.r,X]
  have hb := P.displacement b
  rw [hbx] at hb
  have he : (len P.hi b:ℤ) = P.L := mul_right_cancel₀ (by omega : (P.r:ℤ) ≠ 0) hb
  refine ⟨a,b,Grid.ext _ _ ?_ ?_,by omega⟩
  · have ex := (InnerGrid.equal_x P.hi P.divides a).trans (InnerGrid.equal_x P.hi P.divides b).symm
    change x (target P.hi a) - x u = x (target P.hi b) - x v at ex
    omega
  · have ey := (spec P.hi a).choose_spec.1.2
    have ez := (spec P.hi b).choose_spec.1.2
    change y (target P.hi a) = y u + (len P.hi a:ℤ)*Y P.c 1 at ey
    change y (target P.hi b) = y v + (len P.hi b:ℤ)*Y P.c P.c at ez
    rw [he,vy] at ez
    unfold y' at ez
    omega

theorem negative_move {P : Param} (R : Round.Setup P) {n : ℕ} (hn : 4*R.ro ≤ n) :
    ∃ a, Witness (R.costs hn a) := by
  let C := R.config hn
  have hr : 2 ≤ R.ro := by have := R.re;have := R.rp;omega
  obtain ⟨o,hx,hy⟩ := cell (w := n) (h := 2*n) (a := 1) (b := 1) le_rfl (by omega) le_rfl (by omega)
  let s : Source n (2*n) R.ro := ⟨o,by unfold Start;omega⟩
  obtain ⟨a,b,he,hlt⟩ := collision P
  let A : C.Demand := (s,R.matching a)
  let B : C.Demand := (s,R.matching b)
  have ea : C.label A = a := R.matching.symm_apply_apply a
  have eb : C.label B = b := R.matching.symm_apply_apply b
  have eo : C.loc B 0 = C.loc A 0 := by rw [Config.loc,Config.loc,Config.first_point,Config.first_point]
  have eq : C.stop B 0 = C.stop A 0 := by
    unfold Config.stop Config.output
    rw [eo,ea,eb]
    exact congrArg (C.inside _) he.symm
  have ha : 0 < len C.ho A := (spec C.ho A).choose_spec.2.2.1
  have ewalk := C.inner_walk B ((spec C.ho B).choose_spec.2.2.1)
  rw [eq] at ewalk
  obtain ⟨p,hp⟩ := ewalk
  obtain ⟨q,hq⟩ := C.connector A ha
  let F : C.MoveCosts A R.d := R.costs hn A
  refine ⟨A,cheap_start F _ _ (C.port_mark B 0) (C.port_mark A 1) (p.append q) ?_⟩
  have hd : F.D (C.port A 1) - F.D (C.port B 0) = C.fee A := by
    change F.sep.D (C.loc A 1) - F.sep.D (C.loc B 0) = _
    rw [eo,F.sep.delta A 0 ha,Config.gain,F.sep.outer.one,mul_one]
  rw [hd,Walk.length_append,hp,hq,Config.fee,ea,eb,Nat.cast_add,Nat.cast_add,Nat.cast_one]
  exact add_lt_add_left (Nat.cast_lt.mpr hlt) _
end
end Unlayered.NegativeMove
