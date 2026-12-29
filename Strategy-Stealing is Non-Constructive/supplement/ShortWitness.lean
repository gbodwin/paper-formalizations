import TapeResults
/-! Lines 142–143. Only a conditional implication is obtained from hardness.
    A hypothetical certificate checker remains a machine parameter. -/
namespace Steal.Short
open Code Single

theorem range_bound {n k : Nat} {m : Machine (Cell n)} {s t : State m}
    (w : Walk m s t k) : s.2.pos - k ≤ t.2.pos ∧
      ∀ z : Int, s.2.pos + k ≤ z → t.2.cells z = s.2.cells z := by
  induction w with
  | stop => exact ⟨by omega,fun _ _ => rfl⟩
  | @step s t q a d k _ _ ih =>
    have pos : s.2.pos-1 ≤ move s.2.pos d ∧ move s.2.pos d ≤ s.2.pos+1 := by
      rcases d with _|(_|_) <;> simp [move] <;> omega
    simp only [Head.edit] at ih
    constructor
    · omega
    · intro z e
      rw [ih.2 z (by omega),ite_eq_right (by omega)]

theorem output_length {n k : Nat} {m : Machine (Cell n)} {x y : Bits}
    (w : Writes m x y k) : y.length ≤ 2*k := by
  obtain ⟨q,z,h,_,e⟩ := w
  obtain ⟨l,r⟩ := range_bound h
  change (0:Int) - k ≤ z.pos at l
  have a := e (2*k)
  rw [r _ (by change (0:Int) + k ≤ z.pos + ↑(2*k); omega)] at a
  exact List.getElem?_eq_none_iff.mp a.symm

/-- Three length-delimited fields with a unary header on each field. -/
def field (x : Bits) := List.replicate x.length true ++ false :: x
def pack (q y z : Bits) := field q ++ field y ++ field z
theorem pack_length (q y z : Bits) :
    (pack q y z).length = 2*(q.length + y.length + z.length)+3 := by
  simp [pack,field]; omega

structure Checker (P : Search) where
  machine : TM
  clock : Poly
  size : Poly
  total : ∀ x, ∃ k v, k ≤ clock.atN x.length ∧ machine.halt x k v
  sound : ∀ q, Stream.valid P q → ∀ y z k, machine.halt (pack q y z) k true →
    Stream.accepts P q y
  enough : ∀ q, Stream.valid P q → (∃ y, Stream.accepts P q y) →
    ∃ y z k, y.length + z.length ≤ size.atN q.length ∧
      k ≤ clock.atN (pack q y z).length ∧ machine.halt (pack q y z) k true

def identifies (L : Lang) (bit : Bool) (x : Bits) := (bit = true ↔ L x)

/-- Bound work in both deterministic stages and bound the guessed strings.
    The verifier sees the same query for either choice of tag. -/
def BothSides (L : Lang) (v : TM) :=
  ∃ n, ∃ m : Machine (Cell n), ∃ t w : Poly, ∀ x,
    ∃ q, Writes m x q (t.atN x.length) ∧ ∀ tag,
      identifies L tag x ↔ ∃ y z k, y.length + z.length ≤ w.atN x.length ∧
        (pack q y z).length ≤ w.atN x.length ∧ k ≤ w.atN x.length ∧
        v.halt (pack q y z) k true ∧ y.headD false = tag

theorem consequence {P : Search} (hard : Hard P) (c : Checker P) (L : Lang)
    (space : PSPACE L) : BothSides L c.machine := by
  obtain ⟨n,m,t,h⟩ := hard L space
  let u := Poly.mul (.c 2) t
  let v := c.size.subst u
  let p := Poly.add (.mul (.c 2) (.add u v)) (.c 3)
  let w := Poly.add p (c.clock.subst p)
  refine ⟨n,m,t,w,?_⟩
  intro x
  obtain ⟨q,run,valid,live,decode⟩ := h x
  refine ⟨q,run,?_⟩
  intro tag
  constructor
  · intro a
    obtain ⟨y,z,k,b,d,e⟩ := c.enough q valid live
    have l : q.length ≤ u.atN x.length := output_length run
    have j : y.length + z.length ≤ v.atN x.length :=
      Nat.le_trans b (substitute u c.size _ _ l)
    have f : (pack q y z).length ≤ p.atN x.length := by
      rw [pack_length,Nat.add_assoc q.length]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.add_le_add l j)) 3
    have g := Nat.le_trans d (substitute p c.clock _ _ f)
    have bound : w.atN x.length = p.atN x.length + (c.clock.subst p).atN x.length := rfl
    refine ⟨y,z,k,by have := pack_length q y z; omega,by omega,by omega,e,?_⟩
    exact Bool.eq_iff_iff.mpr ((decode y (c.sound q valid y z k e)).trans (Iff.symm a))
  · rintro ⟨y,z,k,_,_,_,ok,rfl⟩
    exact decode y (c.sound q valid y z k ok)

theorem maker (r : Reisch22) (c : Checker SMMMove) :
    ∀ L, PSPACE L → BothSides L c.machine := consequence (Single.theorem15 r).1.1 c
theorem order (g : Grier27) (c : Checker MPMove) :
    ∀ L, PSPACE L → BothSides L c.machine := consequence (Single.theorem18 g).1 c
end Steal.Short

namespace Steal.Short
open Code Single
theorem obstruction {P : Search} (h : Hard P) {L : Lang} (l : PSPACE L)
    (gap : ∀ v : TM, ¬ BothSides L v) : ¬ Nonempty (Checker P) := by
  rintro ⟨c⟩
  exact gap _ (consequence h c _ l)
end Steal.Short
