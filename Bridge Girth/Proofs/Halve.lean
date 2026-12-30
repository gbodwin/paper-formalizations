import Scatter
set_option autoImplicit false
namespace Bridge.Clean.Hop
open Dye
variable {P V : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p k T m L H i j c : Nat} {r q a : P} {x y z : V}

variable {w d : Nat}

theorem halve (D : Data E s ps vs) (pd : 0<d)
    (cap : ∀ z ∈ s, mass s Prod.fst z.1 ≤ w*d) :
    ∃ (f : V → Nat) (t : Rows P V), t.Sublist s ∧ s.length ≤ 2*t.length ∧
      (∀ x ∈ vs, f x < d) ∧ ∀ a, mass t (key f) a ≤ 2*(w+1) := by
  let B := fun f z => 2*(w+1) < mass s (key f) (key f z)
  let F := fun f => count s (B f)
  have ex : ∃ f, (∀ x ∈ vs, f x < d) ∧ 2*F f ≤ s.length := by
    apply Classical.byContradiction
    intro no
    have low := supportMean (vs := vs) (d := d) (F := fun _ => s.length+1)
      (G := fun f => 2*F f) (fun f fit => Nat.lt_of_not_ge (fun le => no ⟨f,fit,le⟩))
    rw [sConst,sScale] at low
    let C := fun f => total s (fun z => mass s (key f) (key f z))
    have up : sumD d vs (fun f => (w+1)*(2*F f)) ≤ sumD d vs C := by
      apply sMon; intro f
      unfold F C
      rw [← flags,← scale,← scale]
      apply mon
      intro z _
      by_cases b : B f z
      · rw [show flag (B f z)=1 by simp [flag,b],Nat.mul_one,Nat.mul_comm]
        exact Nat.le_of_lt b
      simp [flag,b]
    unfold C at up
    rw [sScale,sScale,sSwap] at up
    have a := mon (s := s) (fun z mz => energy D cap z mz)
    rw [scale,Dye.const] at a
    have t := Nat.le_trans (Nat.mul_le_mul_left d
      (Nat.le_trans (Nat.mul_le_mul_left (w+1) low) up)) a
    rw [show s.length*(d^vs.length*(w+1)*d) = d*((w+1)*(d^vs.length*s.length)) by ac_rfl] at t
    have lt := Nat.le_of_mul_le_mul_left
      (Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left t pd) (Nat.succ_pos _))
      (Nat.pow_pos pd)
    omega
  obtain ⟨f,h,le⟩ := ex
  let t := select s (fun z => ¬ B f z)
  have a : F f + t.length = s.length := part s (B f)
  refine ⟨f,t,sub,by omega,h,?_⟩
  intro u
  by_cases b : ∃ z ∈ t, key f z=u
  · obtain ⟨z,m,rfl⟩ := b
    exact Nat.le_trans (mono sub) (Nat.le_of_not_gt (sel.mp m).2)
  have e : select t (fun z => key f z=u) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro z m; exact b ⟨z,sel.mp m⟩
  simp [mass,count,e]

end Bridge.Clean.Hop
