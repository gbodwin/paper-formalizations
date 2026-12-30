import Islands
set_option autoImplicit false
namespace Bridge.Clean.Hop
open Dye
variable {P V : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p k T m L H i j c : Nat} {r q a : P} {x y z : V}

theorem oneScale (D : Data E s ps vs) (o : Strict A) (free : ∀ k, Free E A k)
    (eh : EH vs.length p H) {b : Nat}
    (low : ps.length*b ≤ s.length)
    (cap : ∀ z ∈ s, mass s Prod.fst z.1 ≤ 2*b) :
    s.length ≤ 66*((H+1)*(H+1))*(p+ps.length) := by
  let h := H+1
  let U := h*h
  let d := b/(63*U)+1
  have pos : 0<U := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have top : b < 63*U*d := Nat.lt_mul_div_succ b (by omega)
  have lim : 2*(126*U+1) ≤ (16*h)*(16*h) := by
    rw [show (16*h)*(16*h) = 256*U by unfold U; rw [show 256=16*16 by rfl]; ac_rfl]; omega
  have z := scatter D o free eh (show 0<d by exact Nat.succ_pos _)
    (w := 126*U) (fun a m => by
      rw [show 126*U*d = 2*(63*U*d) by rw [show 126=2*63 by rfl]; ac_rfl]
      have := cap a m; omega) lim
  have pay : 63*(U*(ps.length*(b/(63*U)))) ≤ s.length :=
    Nat.le_trans (Nat.le_of_eq (by ac_rfl))
      (Nat.le_trans (Nat.mul_le_mul_left ps.length (Nat.mul_div_le b (63*U))) low)
  change s.length ≤ 2*(16*h*(h*(p+ps.length*(b/(63*U)+1)))) at z
  rw [Nat.mul_succ ps.length,← Nat.add_assoc,Nat.add_right_comm,
    show 2*(16*h*(h*(p+ps.length+ps.length*(b/(63*U))))) =
      32*(U*(p+ps.length+ps.length*(b/(63*U)))) by
        unfold U; rw [show 32=2*16 by rfl]; ac_rfl,
    Nat.mul_add U (p+ps.length)] at z
  change s.length ≤ 66*U*(p+ps.length)
  rw [Nat.mul_assoc]; omega

theorem perBand (D : Data E s ps vs) (o : Strict A) (free : ∀ k, Free E A k)
    (eh : EH vs.length p H) (b : Nat) :
    count s (fun x => band s b x.1) ≤ 66*((H+1)*(H+1))*(p+ps.length) := by
  let l := select ps (band s b)
  let t := select s (fun x => band s b x.1)
  have dt : Data (restrict E (inc t)) t l vs :=
    ⟨(D.subsetRows sub).sys,sub.nodup D.nd,sub.nodup D.labels,D.vertices,
      fun x m => sel.mpr ⟨D.row _ (sel.mp m).1,(sel.mp m).2⟩,fun _ m => D.col _ (sel.mp m).1⟩
  have lo : l.length*b ≤ t.length := by
    apply minimum t Prod.fst l b dt.labels
    intro q hq
    have := (sel.mp hq).2
    rw [fixedRow s (band s b) this]
    exact this.1
  have z := oneScale dt o (fun k => (free k).restrictTo (inc t)) eh lo
    (fun _ m => Nat.le_trans (mono sub) (Nat.le_of_lt (sel.mp m).2.2))
  exact Nat.le_trans z (Nat.mul_le_mul_left _ (Nat.add_le_add_left sub.length_le _))

end Bridge.Clean.Hop
