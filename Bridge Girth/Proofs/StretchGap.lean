import StretchBounds
set_option autoImplicit false
namespace Bridge.Clean.Stretch
open Hop Hop.Core Distance Distance.Online
open scoped Classical
variable {n p a b j k m T K U B : Nat} {G H D l w : Arcs} {f g : Nat × Nat → Nat}
  {P : Type} {E : Edge P Nat} {A : P → P → Prop} {s : Rows P Nat} {ps rs : List P}
variable {R C N L : Nat}

/-- Upper bound from L39 and the finite fifth-cutoff removal estimate.
Only the upper direction is needed. No identification of the ordinary
infinite endpoint with the auxiliary extremum is assumed. -/
theorem offlineSmall (hn : 2≤n) (hp : 0<p) (fit : p≤n*n)
    (v : Offline.Value n p R) (small : Fan.removal p ≤ n) : R ≤ 12*n := by
  obtain ⟨u,opt⟩ := Offline.existsOpt (by omega : 0<n) hp
  have lo := (Offline.theorem37 hn hp fit v opt).2.1
  have hi := Fan.betaBound (Offline.dominates (k:=5) opt.1).2 (Nat.le_refl _)
  omega

theorem cubic (hn : 2≤n) (hp : 0<p) (fit : p≤n*n) (hb : 0<b)
    (cap : Universal n p a b m) : n*n*(p*p) ≤ (165*m)^3 := by
  obtain ⟨u,opt⟩ := Strong.existsOpt (by omega : 0<n) p
  have v := strongBound hn fit hb cap opt.1
  apply Nat.le_trans (Strong.theorem29 (by omega) hp opt).2.2
  rw [show 165=33*5 by rfl,Nat.mul_assoc]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_left 33 v) 3

/-- A concrete obstruction to the premise of T51 for these two budgets. -/
theorem ratio (hn : 2≤n) (hp : 0<p) (fit : p≤n*n) (hb : 0<b)
    (cap : Universal n p a b m) (v : Offline.Value n p R)
    (small : Fan.removal p≤n) (wide : (1980*C)^3*n < p*p) : C*R<m := by
  have high := cubic hn hp fit hb cap
  have low := offlineSmall hn hp fit v small
  apply Nat.lt_of_not_ge
  intro h
  have bad : n*n*(p*p) ≤ n*n*((1980*C)^3*n) := by
    calc
      _ ≤ (165*m)^3 := high
      _ ≤ (165*(C*(12*n)))^3 := Nat.pow_le_pow_left (Nat.mul_le_mul_left _
        (Nat.le_trans h (Nat.mul_le_mul_left C low))) 3
      _ = _ := by
        rw [show 165*(C*(12*n))=(1980*C)*n by rw [show 1980=165*12 by rfl];ac_rfl,
          Nat.mul_pow,Nat.pow_succ n 2,Nat.pow_two]
        ac_rfl
  exact Nat.not_le_of_gt wide (Nat.le_of_mul_le_mul_left bad (Nat.mul_pos (by omega) (by omega)))

/-- The budgets have n = j*t² and p = j*t. Both may exceed any threshold.
The graph removal premise is isolated, independent of the stretch. -/
theorem budgets (graph : Fan.TriangleRemoval) (C N : Nat) :
    ∃ n p, 2≤n ∧ 0<p ∧ N≤p ∧ p≤n ∧ Fan.removal p≤n ∧ (1980*C)^3*n < p*p := by
  let j := (1980*C)^3+1
  have jp : 0<j := Nat.succ_pos _
  obtain ⟨L,h⟩ := Fan.savings graph j jp
  let t := N+L+2
  let p := j*t
  let n := p*t
  have le : t≤p := Nat.le_mul_of_pos_left _ jp
  have lt : 2≤t := by unfold t;omega
  have big : p≤n := Nat.le_mul_of_pos_right _ (by omega)
  have eq : p*p=j*n := by unfold n p;ac_rfl
  refine ⟨n,p,by omega,by omega,by unfold t at le;omega,big,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ jp
    rw [←eq]
    exact h p (by unfold t at le;omega)
  rw [eq]
  exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by omega)

/-- The necessary comparison fails arbitrarily far out, even for
positive integral weights and a single fixed rational stretch. -/
theorem separation (graph : Fan.TriangleRemoval) (ha : b≤a) (hb : 0<b) (C N : Nat) :
    ∃ n p R m, 2≤n ∧ 0<p ∧ N≤p ∧ p≤n ∧ Offline.Value n p R ∧ ADP n p a b m ∧ C*R<m := by
  obtain ⟨n,p,hn,hp,large,le,small,wide⟩ := budgets graph C N
  obtain ⟨R,v⟩ := Offline.existsValue n p
  obtain ⟨m,w⟩ := existsADP n p ha
  have fit : p≤n*n := Nat.le_trans le (Nat.le_mul_of_pos_left _ (by omega))
  exact ⟨n,p,R,m,hn,hp,large,le,v,w,ratio hn hp fit hb w.1 v small wide⟩

end Bridge.Clean.Stretch
