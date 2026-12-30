import Clock58
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)


variable {E : V → V → Prop} {q : Query F J} {j m n : ℕ}
abbrev track (t : ℕ) (E : V → V → Prop) := graph F J P t (fun _ _ => E)
abbrev aboard (t d : ℕ) (E : V → V → Prop) (q : Query F J) :=
  Live (track F J P t E) (start F J t q.x) (last F J t (request F J q).2) (cost l t d)
def rowNo (e : Bridge F J) := 2*e.1.val + (match e.2.2 with | .inl _ => 0 | .inr _ => 1)
def mainLine (q : Query F J) (i : ℕ) (hi : i<2*l) : Bridge F J :=
  (⟨i/2,by omega⟩,site F J q i, if i%2=0 then .inl q.a else .inr q.b)

structure Setup (t h d : ℕ) (E : V → V → Prop) (q : Query F J) : Prop where
  hl : 2≤l
  ht : 0<t
  hd : 0<d
  slack : cost l t d < cost l t h+2*t
  sym : ∀ a b, E a b → E b a
  level : ∃ H : V → ℕ, (∀ x, H (P.left x)=0) ∧ (∀ y, H (P.right y)=h) ∧
    ∀ u v, E u v → near (H u) (H v)
  long : ∀ n, Walk E (P.left q.a) (P.right q.b) n → d≤n
  safe : Walk E (P.left q.a) (P.right q.b) d
  min : ∀ n, Walk (track F J P t E) (start F J t q.x)
    (last F J t (request F J q).2) n → cost l t d ≤ n

variable [Inhabited V] (S : Setup F J P t h d E q)
include S
theorem canonicalPut {i} (hi : i≤2*l) {x : Site F J} {u : V}
    (w : aboard F J P t d E q (put F J t i x u)) : x=site F J q i := by
  obtain ⟨m,p,a,b⟩ := w
  obtain ⟨H,c,g,f⟩ := S.level
  by_contra r
  have k := excursion F J P (E:=fun _ _ => E) S.ht c g (fun _ _ => f) S.hl q hi r a b
  have := S.slack
  omega

omit [Inhabited V] in
theorem propagate {e : Bridge F J} {a : ℕ} (u : 0<a) (v : a<t)
    (m : aboard F J P t d E q (wire F J P t e a)) :
    aboard F J P t d E q (wire F J P t e (a-1)) ∧
    aboard F J P t d E q (wire F J P t e (a+1)) := by
  let j : Fin (t-1) := ⟨a-1,by omega⟩
  have x : wire F J P t e a=middle F J e j := by simp [wire,middle,u.ne',v,j]
  rw [x] at m
  obtain ⟨y,z,n,g,k,c,b⟩ := surround (fun _ _ e => Or.symm e) S.min m
    (by simp [start,middle]) (by simp [last,middle])
  have nearMid {r} (p : track F J P t E (middle F J e j) r) :
      r=wire F J P t e (a-1) ∨ r=wire F J P t e (a+1) := by
    generalize eq : middle F J (V:=V) e j = w at p
    rcases p with k|k
    · cases k with
      | inner => exact False.elim (apart F J _ _ _ _ _ eq.symm)
      | part =>
        obtain ⟨rfl,w⟩ := pin F J P eq.symm
        change _=a-1+1 at w
        exact Or.inr (by rw [show a-1+1=a by omega] at w;rw [w])
    cases k with
    | inner => exact False.elim (apart F J _ _ _ _ _ eq.symm)
    | part =>
      obtain ⟨rfl,w⟩ := pin F J P eq.symm
      exact Or.inl (by rw [Nat.succ.inj w])
  rcases nearMid g with rfl|rfl <;> rcases nearMid k with rfl|rfl <;> first | contradiction | exact ⟨c,b⟩ | exact ⟨b,c⟩

omit [Inhabited V] in
theorem both {e : Bridge F J} {a : ℕ} (u : a≤t)
    (m : aboard F J P t d E q (wire F J P t e a))
    (w : 0<a ∨ aboard F J P t d E q (wire F J P t e (a+1)))
    (v : a<t ∨ aboard F J P t d E q (wire F J P t e (a-1))) :
    aboard F J P t d E q (beginAt F J P t e) ∧ aboard F J P t d E q (endAt F J P t e) := by
  have ht := S.ht
  let A := fun i => aboard F J P t d E q (wire F J P t e i)
  have left (i : ℕ) (hi : i<t) (h : A i) : A 0 := by
    induction i with
    | zero => exact h
    | succ i ih => exact ih (by omega) (propagate F J P S (by omega) hi h).1
  have right (i : ℕ) (hi : i≤t) (p : 0 < i) (h : A i) : A t := by
    have go (j : ℕ) (hj : i≤j) (u : j≤t) : A j := by
      induction j,hj using Nat.le_induction with
      | base => exact h
      | succ j hj ih => exact (propagate F J P S (by omega : 0<j) u (ih (by omega))).2
    exact go t hi le_rfl
  have k : A 0 := v.elim (fun r => left a r m) (left (a-1) (by omega))
  have j : A t := w.elim (fun r => right a u r m) (fun z => by
    by_cases r : 0<a
    · exact right a u r m
    exact right (a+1) (by omega) (by omega) z)
  simpa [A,wire,ht.ne'] using And.intro k j

end Tower
end
