import ExpandFront
set_option autoImplicit false
namespace Bridge.Clean.Time.Nest.Scale.Iter
open Dye
variable {P V : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {k b h : Nat} {q a t r c i j w : P}
  {x y z u v X Y : V} {F : Levels s E A b h}
variable {d : Nat}
variable {l : List P} {n m N B : Nat}

open scoped Classical
noncomputable def ht (F : Levels s E A b h) (ps : List P) (vs : List V) (B m : Nat) (q t : P) :=
  if e : ∃ i, i<m ∧ Deep F ps vs B q i t ∧ ¬Deep F ps vs B q (i+1) t
    then Classical.choose e else 0

def paid (F : Levels s E A b h) (ps : List P) (vs : List V) (B m : Nat) (x : V) (q t : P) :=
  A q t ∧ t ∈ ps ∧ nextAt F ps q (Deep F ps vs B q (ht F ps vs B m q t)) t x

noncomputable def extras (F : Levels s E A b h) (ps : List P) (vs : List V) (B m : Nat) (x : V) := pairs ps (fun q t => flag (paid F ps vs B m x q t))



structure Params (L : Law E A s k) (D : Data E s ps vs)
    (F : Levels s E A b h) (B m : Nat) : Prop where
  lim : 2*m+3 ≤ k
  pos : 0<m
  gap : h<B^m

variable {L : Law E A s k} {D : Data E s ps vs} (p : Params L D F B m)

include p

theorem heightSpec (ma : t ∈ ps) (qt : A q t) :
    let i := ht F ps vs B m q t
    i<m ∧ Deep F ps vs B q i t ∧
    count vs (nextAt F ps q (Deep F ps vs B q i) t) ≤ B := by
  have no := shallow (F := F) L D p.lim p.pos p.gap ma qt
  obtain ⟨j,u,v,w⟩ := Nest.splitAt (fun i => ¬ Deep F ps vs B q i t) p.pos no
  have f : Deep F ps vs B q j t := by
    rcases w with rfl|w
    · exact True.intro
    exact Classical.byContradiction w
  have z : ∃ i, i<m ∧ Deep F ps vs B q i t ∧ ¬Deep F ps vs B q (i+1) t := ⟨j,u,f,v⟩
  have a := Classical.choose_spec z
  dsimp only [ht]
  rw [dite_eq_left z]
  exact ⟨a.1,a.2.1,Nat.le_of_not_gt a.2.2⟩

theorem bill :
    total vs (extras F ps vs B m) ≤ ps.length*ps.length*B := by
  unfold extras pairs
  rw [swap,Nat.mul_assoc,← Dye.const,← Dye.const]
  apply mon; intro q _
  rw [swap]; apply mon; intro t mt
  rw [flags]
  by_cases qt : A q t
  · apply Nat.le_trans _ (heightSpec p mt qt).2.2
    exact weaker (fun _ _ e => e.2.2)
  have f : count vs (fun x => paid F ps vs B m x q t) = 0 := by
    rw [← flags]
    exact Trace.zeroSum (fun x _ => by simp [flag,paid,qt])
  omega

theorem mustPay (mt : t ∈ ps) (mr : r ∈ ps) (e : exitAt F x q t r)
    (same : ht F ps vs B m q t = ht F ps vs B m q r) :
    paid F ps vs B m x q t := by
  have qr := L.ord.trans _ _ _ e.1.1 e.1.2.1
  refine ⟨e.1.1,mt,r,mr,e,?_⟩
  rw [same]; exact (heightSpec p mr qr).2.1

end Bridge.Clean.Time.Nest.Scale.Iter
