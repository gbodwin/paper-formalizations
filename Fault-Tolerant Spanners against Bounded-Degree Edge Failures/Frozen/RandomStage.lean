prelude
import RandomCover
namespace Lottery
open JointCover Fabric Host SparseHost Bounds Pad Paper Grid Uniform Corrected Rounding
variable {V E I : Type} [DecidableEq V] [DecidableEq E]
  {phys : E → V × V} {input : List E} {vs : List V} {n f m u : Nat}
  {seeds : List I}

theorem exponent (hu : 0 < u) (n f m : Nat) :
    400*(4*passes n f m u) ≤ congestion n f m u := by
  rw [congestion,(Uniform.shape u).1,← Nat.mul_assoc,Nat.mul_comm 1600 (passes _ _ _ _)]
  exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos hu))

theorem amplification (hu : 0 < u) (hm : 1 < m) (f : Nat) :
    n^6*(n*n) ≤ 2^(4*passes n f m u) := by
  have hd : 0 < depth u := Nat.mul_pos (by decide) hu
  have hm' : 0 < m := by omega
  have hb : 0 < Bounds.budget (overlapCap m u) f m u (hops u) := by
    have ht : 0 < target f m u (hops u) :=
      Nat.lt_of_lt_of_le (Nat.pow_pos hm') (Nat.le_max_left _ _)
    exact Nat.mul_pos (Nat.mul_pos hd (Nat.mul_pos (Nat.pow_pos hm') (Nat.pow_pos hm')))
      (Nat.mul_pos (by decide) (Nat.mul_pos hd (by omega)))
  have h : n ≤ 2^((n*Bounds.budget (overlapCap m u) f m u (hops u)).log2+3) :=
    Nat.le_trans (Nat.le_mul_of_pos_right _ hb)
      (Nat.le_trans (Nat.le_of_lt Nat.lt_log2_self)
        (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [← Nat.pow_two,← Nat.pow_add,passes,iterations]
  rw [show ∀ i : Nat, 4*(i*2)=i*(6+2) from fun i => by omega,Nat.pow_mul]
  exact Nat.pow_le_pow_left h _

variable (w : Stage phys input vs f (base vs.length u) u)
abbrev Tag (z : Nat) := Wire (Fin z) Word
noncomputable def jobs := (List.finRange w.z).flatMap (links w.B)
def feasible (seeds : List I) (paths : Tag w.z → I → List E) :=
  Options (Pad.physical w.B) phys (jobs w) w.residual (hops u)
    (congestion vs.length f (base vs.length u) u) seeds paths ∧
  ∀ a ∈ jobs w, ∀ i ∈ seeds, (Pad.physical w.B a).1 = (Pad.physical w.B a).2 → paths a i = []

theorem available (hs : 0 < seeds.length) :
    ∃ paths, feasible w seeds paths := by
  obtain ⟨paths,opt,sub⟩ := menu (plans := fun _ => w.route) hs (fun _ _ => w.embed)
  refine ⟨paths,opt,?_⟩
  intro a ha i hi eq
  have h := sub a ha i hi
  rw [w.idle a eq] at h
  simpa using h

noncomputable def output (paths : Tag w.z → I → List E) (t : Tag w.z → I) :=
  unite input w.kept ((jobs w).flatMap (pick paths t))

theorem budget_load :
    let r := root (vs.length.log2+1) u
    let C := congestion vs.length f (base vs.length u) u
    f*(r*(11*C/10*cost u)) ≤ w.b := by
  intro r C
  have h : 11*C/10 ≤ 168*C := by omega
  apply Nat.le_trans _ w.loadbound
  unfold outW outC base
  apply Nat.mul_le_mul_left
  apply Nat.le_trans (Nat.mul_le_mul_left r (Nat.mul_le_mul_right _ h))
  change r*(168*C*cost u) ≤ r*168*(C*cost u)
  exact Nat.le_of_eq (by ac_rfl)

theorem stage (d : I) {paths : Tag w.z → I → List E} (opt : feasible w seeds paths)
    (hv : ∀ v, v ∈ vs) (nd : input.Nodup) (inj : ∀ e e', phys e = phys e' → e = e')
    (hu : 0 < u) (hf : 0 < f) (hn : 0 < vs.length) :
    Sample.count (draw d seeds (jobs w)) (fun t =>
      ¬ result phys input (output w paths t) f ((outL u)^(40*u+2))
        (sparsity vs.length f (base vs.length u) u)) * vs.length^6 ≤
      (draw d seeds (jobs w)).length := by
  let m := base vs.length u
  let r := root (vs.length.log2+1) u
  obtain ⟨hr,_,hs,_⟩ := root_bounds hu (Nat.succ_pos vs.length.log2)
  have hsize : vs.length ≤ r^(20*u) := Nat.le_trans (Nat.le_of_lt Nat.lt_log2_self) hs
  have cov := padded_cover w.B w.geo
  obtain ⟨hc,hl⟩ := positive (n := vs.length) (f := f) (m := m) hu
  have bound := random_cover d hv nd inj w.split cov hr hsize (budget_load w) hf hc hl
    (exponent hu _ _ _) opt.1
  have ha := amplification (n := vs.length) hu (base_spec hu vs.length).1 f
  apply Nat.le_of_mul_le_mul_right (c := vs.length*vs.length) _ (Nat.mul_pos hn hn)
  rw [Nat.mul_assoc,Nat.mul_comm (draw _ _ _).length]
  apply Nat.le_trans (Nat.mul_le_mul_left _ ha)
  apply Nat.le_trans _ bound
  apply Nat.mul_le_mul_right
  unfold Sample.count
  apply mono
  intro t _
  by_cases h : result phys input (output w paths t) f ((outL u)^(40*u+2))
      (sparsity vs.length f m u)
  · rw [Sample.no (fun h' => h' h)]; exact Nat.zero_le _
  · have upgrade : ∀ H, result phys input H f ((outL u)^(40*u+2))
        (w.kept.length + vs.length*(overlapCap m u*(2*(depth u*(w.b+w.b))))*hops u) →
        result phys input H f ((outL u)^(40*u+2)) (sparsity vs.length f m u) :=
      fun _ h' => ⟨h'.1,h'.2.1,Nat.le_trans h'.2.2
        (Nat.add_le_add w.charge (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ w.supply)))⟩
    exact Nat.le_of_eq (congrArg Sample.bit (propext
      ⟨fun _ h' => h (upgrade _ h'),fun _ => h⟩))
end Lottery
