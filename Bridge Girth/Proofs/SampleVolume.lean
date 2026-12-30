import SampleMass
set_option autoImplicit false
namespace Bridge.Clean.Sampling
variable {P V X : Type} {s : Rows P V} {ps : List P} {vs : List V} {E : Edge P V}
  {a b q r t : P} {x y z u v : V} {h n d : Nat}
open scoped Classical
open Dye Time.Nest
variable {Y : Type} {l : List X} {m : List Y} {L C K p n' : Nat}

theorem equalRank (D : Data E s ps vs) (i : inc s a x) (j : inc s a y)
    (e : raw s E a x=raw s E a y) : x=y := by
  apply Classical.byContradiction
  intro ne
  rcases D.sys.total i j ne with z|z <;> have := rising D z <;> omega

theorem volume (D : Data E s ps vs) (r : P) (ph : 2≤h)
    (len : mass s Prod.fst r≤L) (deg : ∀ x∈vs, mass s Prod.snd x≤d) :
    (sample s E vs h r).length≤L*(d*h) := by
  let out := table (row s vs r) (fun x => table (select ps (fun a => inc s a x))
    (fun _ => List.range h))
  have max : out.length≤L*(d*h) := by
    rw [← dim D] at len
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ len)
    apply tableMax
    intro x i
    have small := deg _ (sel.mp i).1
    rw [← dimCol D] at small
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ small)
    apply tableMax
    simp
  apply Nat.le_trans _ max
  apply Scale.Iter.byChoice (fun u z => inc s z.2.1 u ∧
    raw s E z.2.1 u = raw s E z.2.1 z.1 + z.2.2) (sub.nodup D.vertices)
  · intro u i
    obtain ⟨_,x,a,j,_,g,e⟩ := sel.mp i
    obtain ⟨m,q⟩ := D.sys.support g
    have := rising D g
    exact ⟨(x,a,raw s E a u-raw s E a x),member.mpr ⟨sel.mpr ⟨D.col _ j,j⟩,
      member.mpr ⟨sel.mpr ⟨D.row _ m,m⟩,List.mem_range.mpr (by omega)⟩⟩,
      q,(Nat.add_sub_of_le (Nat.le_of_lt this)).symm⟩
  exact fun _ _ _ i j => equalRank D i.1 j.1 (i.2.trans j.2.symm)

theorem triangle {B : Nat} (D : Board E s ps vs) {ws : List V} {rs : List P}
    (nd : ws.Nodup) (nr : rs.Nodup)
    (lo : 6≤B) (big : ∀ r∈rs, B≤(row s ws r).length) :
    B*rs.length ≤ 6*ws.length ∨ B^3*rs.length ≤ 1728*(ws.length*ws.length) := by
  let f := fun r x => r∈rs ∧ x∈ws
  let t := retained s f
  have z := D.data.filtered f
  have d : Data (restrict E f) t rs ws :=
    ⟨z.sys,z.nd,nr,nd,fun _ i => (sel.mp i).2.1,fun _ i => (sel.mp i).2.2⟩
  have b : B*rs.length≤t.length := by
    rw [Nat.mul_comm]
    apply minimum t Prod.fst rs B nr
    intro r i
    rw [← dim d]
    apply Nat.le_trans (big r i)
    apply (sub.nodup nd).length_le_of_subset
    intro x j
    obtain ⟨w,u⟩ := sel.mp j
    exact sel.mpr ⟨w,sel.mpr ⟨u,i,w⟩⟩
  by_cases e : B*rs.length≤6*ws.length
  · exact .inl e
  have live : 0<t.length := by omega
  obtain ⟨a,i⟩ := List.exists_mem_of_ne_nil t (List.length_pos_iff.mp live)
  have pp := List.length_pos_of_mem (d.row _ i)
  have pn := List.length_pos_of_mem (d.col _ i)
  have v := Nat.le_trans (Nat.mul_le_mul_right rs.length lo) b
  have g := Strong.Compare.theorem80 pn pp
    (show Feasible false ws.length rs.length 4 t.length from
      ⟨_,_,_,_,_,_,_,rfl,d,D.free.restrictTo f,rfl,rfl,rfl⟩)
    (by decide) (by omega) v
  have h' := Nat.le_trans (Nat.pow_le_pow_left b 3) g
  rw [Nat.mul_pow,Nat.pow_succ rs.length,Nat.pow_two rs.length,
    Nat.mul_comm (rs.length*rs.length),← Nat.mul_assoc,← Nat.mul_assoc 1728] at h'
  exact .inr (Nat.le_of_mul_le_mul_right h' (Nat.mul_pos pp pp))
end Bridge.Clean.Sampling
