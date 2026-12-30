import SampleDyadic
set_option autoImplicit false
namespace Bridge.Clean.Sampling
variable {P V X : Type} {s : Rows P V} {ps : List P} {vs : List V} {E : Edge P V}
  {a b q r t : P} {x y z u v : V} {h n d : Nat}
open scoped Classical
open Dye Time.Nest
variable {Y : Type} {l : List X} {m : List Y} {L C K p n' : Nat}

variable {j B Z : Nat} {ws : List V}

theorem radius (pp : 0<p) (Z : Nat) :
    ∃ j, 6≤j ∧ Z^2≤p*j^3 ∧ (j=6 ∨ p*j^3≤8*Z^2) := by
  let P := fun i : Nat => 6≤i ∧ Z^2≤p*i^3
  have start : P (Z^2+6) := by
    have hi := Nat.pow_le_pow_right (by omega : 0<Z^2+6) (by decide : 1≤3)
    rw [Nat.pow_one] at hi
    have b := Nat.mul_le_mul_right ((Z^2+6)^3) pp
    rw [Nat.one_mul] at b
    exact ⟨by omega,by omega⟩
  obtain ⟨j,⟨lo,hi⟩,least⟩ := Distance.leastSize P _ start
  refine ⟨j,lo,hi,?_⟩
  by_cases eq : j=6
  · exact .inl eq
  have b : p*(j-1)^3≤Z^2 := by
    by_cases k : Z^2≤p*(j-1)^3
    · have := least (j-1) ⟨by omega,k⟩;omega
    omega
  have e := Nat.mul_le_mul_left p (Nat.pow_le_pow_left (by omega : j≤2*(j-1)) 3)
  rw [Nat.mul_pow,Nat.mul_left_comm p,show 2^3=8 by decide] at e
  exact .inr (by omega)

theorem momentCap (D : Board E s ps vs) (nd : ws.Nodup) (sizeV : ws.length≤Z)
    (cap : ∀ r∈ps, (row s ws r).length≤B) (lo : 6≤j) (high : Z^2≤ps.length*j^3) :
    moment s ps ws≤13825*(ps.length*(j*j))+48*(B*Z) := by
  by_cases small : B<j
  · have := trivialBound (s:=s) (ws:=ws) (rs:=ps) (j:=j) (fun _ m =>
      Nat.le_trans (cap _ m) (Nat.le_of_lt small))
    omega
  let pred := fun r => (row s ws r).length<j
  let a := select ps pred
  let b := select ps (fun r => ¬pred r)
  have h := dyadic (rs:=b) D nd (sub.nodup D.data.labels) lo
    (fun _ m => Nat.le_of_not_lt (sel.mp m).2) (fun _ m => cap _ (sel.mp m).1)
    (by omega)
  have a1 := trivialBound (s:=s) (ws:=ws) (rs:=a) (j:=j)
    (fun _ m => Nat.le_of_lt (sel.mp m).2)
  have short := Nat.le_trans a1 (Nat.mul_le_mul_right _ (sub (s:=ps) (P:=pred)).length_le)
  have z := Nat.le_trans (Nat.pow_le_pow_left sizeV 2) high
  rw [Nat.pow_two,Nat.pow_succ,Nat.pow_two,← Nat.mul_assoc,Nat.mul_comm _ j] at z
  have t := Nat.mul_le_mul_left (j*B) sizeV
  have tall : moment s b ws≤13824*(ps.length*(j*j))+48*(B*Z) := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<j)
    rw [Nat.mul_add,Nat.mul_left_comm j 13824,Nat.mul_left_comm j 48,← Nat.mul_assoc j B]
    omega
  rw [show moment s ps ws=moment s a ws+moment s b ws from separate ps _ pred]
  omega

theorem sampled (D : Board E s ps vs) (ph : 2≤h) (pp : 0<ps.length)
    (len : ∀ r∈ps, mass s Prod.fst r≤B) (degree : ∀ x∈vs, mass s Prod.snd x≤d)
    (fit : 2*B≤K*(h-1)) :
    let R := (sheet s E ps vs).length
    let Z := B*(d*h)
    ∃ j, (j=6 ∨ ps.length*j^3≤8*Z^2) ∧
      R*R ≤ ps.length*(ps.length*K)*
        (R+2*(ps.length*(13825*(ps.length*(j*j))+48*(B*Z)))) := by
  let Z := B*(d*h)
  obtain ⟨j,lo,hi,alt⟩ := radius pp Z
  refine ⟨j,alt,Nat.le_trans (aggregate D ph len fit) ?_⟩
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  rw [← Dye.const]
  apply mon
  intro r i
  apply momentCap D (sub.nodup D.data.vertices) (volume D.data r ph (len r i) degree) _ lo hi
  intro q v
  apply Nat.le_trans _ (len _ v)
  rw [← dim D.data]
  exact mono sub
end Bridge.Clean.Sampling
