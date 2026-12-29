import RegroupChain
namespace DynamicSpanners.Regroup
open Finset

/-- a is the ratio of block width K to threshold d. -/
structure Scale (n x a h M : ℕ) : Prop where
  ap : 0 < a
  hp : 0 < h
  load : n ≤ a*M
  rows : n*a ≤ M^2
  draws : x*n ≤ (a*h^2)*(M*h)
  extra : x ≤ M*h

theorem scale44 {n x q h : ℕ} (qp : 0 < q) (hp : 0 < h) (hq : h ≤ q)
    (nq : n ≤ q^9) (xh : x ≤ h^3) : Scale n x (q^3) h (q^6) := by
  refine ⟨Nat.pow_pos qp,hp,nq.trans (le_of_eq (by ring)),?_,?_,?_⟩
  · exact (Nat.mul_le_mul_right _ nq).trans (le_of_eq (by ring))
  · exact (Nat.mul_le_mul xh nq).trans (le_of_eq (by ring))
  · rw [Nat.pow_succ h 2] at xh
    exact xh.trans (Nat.mul_le_mul_right _
      ((Nat.pow_le_pow_left hq 2).trans (Nat.pow_le_pow_right qp (by decide))))

theorem scale45 {n x q h : ℕ} (qp : 0 < q) (hp : 0 < h) (hq : h ≤ q)
    (nq : n ≤ q^4) (xh : x ≤ h^4) : Scale n x (q*h) h (q^3) := by
  refine ⟨Nat.mul_pos qp hp,hp,?_,?_,?_,?_⟩
  · exact nq.trans ((Nat.le_mul_of_pos_right _ hp).trans (le_of_eq (by ring)))
  · exact (Nat.mul_le_mul nq (Nat.mul_le_mul_left _ hq)).trans (le_of_eq (by ring))
  · exact (Nat.mul_le_mul xh nq).trans (le_of_eq (by ring))
  · rw [Nat.pow_succ h 3] at xh
    exact xh.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hq 3))

theorem palette {n x a h M : ℕ} (r : Scale n x a h M) :
    draws n x (a*h^2) ≤ 2*M*h := by
  let d := a*h^2
  have pos : 0 < d := Nat.mul_pos r.ap (Nat.pow_pos r.hp)
  have z : x*(n/(d+1)) ≤ M*h := by
    apply Nat.le_of_mul_le_mul_left _ pos
    apply le_trans _ r.draws
    rw [Nat.mul_left_comm,Nat.mul_comm d]
    exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ (Nat.le_succ d)).trans (Nat.div_mul_le_self ..))
  change x*(n/(d+1)+1) ≤ _
  rw [Nat.mul_succ,Nat.mul_assoc 2]
  have := r.extra
  omega

variable {V : Type*} [LinearOrder V] [Fintype V] {x a h M : ℕ}
  {G : Graph V} {F J : Book V}

theorem counts (r : Scale (Fintype.card V) x a h M)
    (f : Fits (a*(a*h^2)) G F) (j : Fits (a*(a*h^2)) (residual (a*h^2) F) J) :
    F.card ≤ 3*M^2 ∧ J.card ≤ 7*M^2 ∧ J.card*(a*h^2) ≤ 7*M^2*h^2 := by
  let n := Fintype.card V
  let d := a*h^2
  let K := a*d
  have dp : 0 < d := Nat.mul_pos r.ap (Nat.pow_pos r.hp)
  have kp : 0 < K := Nat.mul_pos r.ap dp
  have nn : n ≤ M^2 := (Nat.le_mul_of_pos_right n r.ap).trans r.rows
  have n2 : G.card ≤ M^2*K := by
    apply (denseBound G).trans
    apply (Nat.pow_le_pow_left r.load 2).trans
    exact (Nat.le_mul_of_pos_right _ (Nat.pow_pos r.hp (n := 2))).trans
      (le_of_eq (by unfold K d; ring))
  have one : F.card ≤ 3*M^2 := by
    apply Nat.le_of_mul_le_mul_right _ kp
    exact (f.2.trans (Nat.add_le_add (Nat.mul_le_mul_right _ nn)
      (Nat.mul_le_mul_left _ n2))).trans (le_of_eq (by ring))
  have second : J.card*a ≤ 7*M^2 := by
    apply Nat.le_of_mul_le_mul_right _ dp
    rw [Nat.mul_assoc]
    exact (j.2.trans (Nat.add_le_add (show n*(a*d) ≤ M^2*d by rw [←Nat.mul_assoc]; exact Nat.mul_le_mul_right d r.rows)
      (Nat.mul_le_mul_left 2 ((mass ..).trans (Nat.mul_le_mul_right d one))))).trans
      (le_of_eq (by ring))
  exact ⟨one,(Nat.le_mul_of_pos_right _ r.ap).trans second,
    by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ second⟩

theorem compiled (r : Scale (Fintype.card V) x a h M)
    (f : Fits (a*(a*h^2)) G F) (j : Fits (a*(a*h^2)) (residual (a*h^2) F) J)
    (xs : List V) (hit : Hit (a*h^2) (F ∪ J) (seed x xs (a*h^2))) :
    let H := answer G F J (seed x xs (a*h^2)) (a*h^2)
    Spanner 5 G H ∧ H.card ≤ 25*M^2*h^2 := by
  obtain ⟨one,two,three⟩ := counts r f j
  obtain ⟨span,bill⟩ := twice f.1 j.1 (fun i m => hit i (mem_union_left _ m))
    (fun i m => hit i (mem_union_right _ m))
  have z : (seed x xs (a*h^2)).card ≤ 2*M*h := (sample_size ..).trans (palette r)
  refine ⟨span,bill.trans ?_⟩
  have ne := (Nat.add_le_add one two).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos r.hp (n := 2)))
  exact (Nat.add_le_add (Nat.add_le_add ne (Nat.mul_le_mul_left 2
    (Nat.pow_le_pow_left z 2))) three).trans (le_of_eq (by ring))
end DynamicSpanners.Regroup
