import HopBand
set_option autoImplicit false
namespace Bridge.Clean.Hop
open Dye
variable {P V : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p k T m L H i j c : Nat} {r q a : P} {x y z : V}

theorem uncap {l : List P} (d : Data E s l vs) (free : Free E A l.length)
    (k : Nat) : Free E A k := by
  intro r m w e _ z
  let labels := fun i => if i < m then e i else r
  have fits : ∀ i ∈ List.range (m+1), labels i ∈ l := by
    intro i hi
    unfold labels
    split
    · next lt => exact d.row (e i,w i) (d.sys.support (z.step i lt)).1
    · exact d.row (r,w 0) (d.sys.support z.river).1
  have size := cardMap List.nodup_range l fits (by
    intro i hi j' hj h'
    have a' := List.mem_range.mp hi
    have b' := List.mem_range.mp hj
    unfold labels at h'
    split at h' <;> split at h'
    · rcases Nat.lt_trichotomy i j' with lt|eq'|gt
      · exact False.elim (z.paths i j' lt (by omega) h')
      · exact eq'
      · exact False.elim (z.paths j' i gt (by omega) h'.symm)
    · exact False.elim (z.diff i (by omega) h')
    · exact False.elim (z.diff j' (by omega) h'.symm)
    omega)
  rw [List.length_range] at size
  exact free size z

theorem allSizes (d : Data E s ps vs) (o : Strict A) (free : ∀ k, Free E A k)
    (eh : EH vs.length p H) (space : min vs.length ps.length ≤ 2^j) :
    s.length ≤ 2*((j+1)*(66*((H+1)*(H+1))*(p+ps.length))) := by
  let a := s.length/(2*ps.length) + 1
  let w := fun x : P × V => mass s Prod.fst x.1
  let small := fun x => w x < a
  have loss : 2*count s small ≤ s.length := by
    have bound : count s small ≤ ps.length*(s.length/(2*ps.length)) := by
      apply capacity _ Prod.fst _ _ (fun x hx => d.row x (sel.mp hx).1)
      intro q _
      by_cases e : mass s Prod.fst q < a
      · apply Nat.le_trans (mono sub)
        exact Nat.le_of_lt_succ e
      · have nil : select (select s small) (fun x => x.1 = q) = [] := by
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro x hx
          obtain ⟨h,eq⟩ := sel.mp hx
          have hlt := (sel.mp h).2
          change mass s Prod.fst x.1 < a at hlt
          rw [eq] at hlt
          exact e hlt
        unfold mass count
        rw [nil]; exact Nat.zero_le _
    have le := Nat.mul_le_mul_left 2 bound
    rw [← Nat.mul_assoc] at le
    exact Nat.le_trans le (Nat.mul_div_le _ _)
  have max : ∀ x ∈ s, w x < a*2^(j+1) := by
    intro x hx
    have ha : 1 ≤ a := Nat.le_add_left _ _
    rw [Nat.pow_succ,← Nat.mul_assoc]
    rcases Nat.le_total vs.length ps.length with h|h
    · rw [Nat.min_eq_left h] at space
      have l := d.rowBound x.1
      have l' := Nat.mul_le_mul_right (2^j) ha
      rw [Nat.one_mul] at l'
      unfold w; have : 0 < 2^j := Nat.pow_pos (by decide)
      omega
    · rw [Nat.min_eq_right h] at space
      have pp := List.length_pos_of_mem (d.row x hx)
      have le := Nat.lt_mul_div_succ s.length (Nat.mul_pos (by decide : 0 < 2) pp)
      have l := Nat.mul_le_mul_right 2 (Nat.mul_le_mul_left a space)
      rw [Nat.mul_comm (2 * ps.length), Nat.mul_left_comm a, Nat.mul_comm 2] at le
      have eq : w x ≤ s.length := sub.length_le
      exact Nat.lt_of_le_of_lt eq (Nat.lt_of_lt_of_le le l)
  obtain ⟨b,top⟩ := interval s w a (j+1)
  have enough := weaker (s := s) (P := fun x => ¬ small x)
    (Q := fun x => a ≤ w x ∧ w x < a*2^(j+1))
    (fun x hx ne => ⟨Nat.le_of_not_lt ne,max x hx⟩)
  have split := part s small

  have upper : count s (fun x => b ≤ w x ∧ w x < 2*b) ≤ 66*((H+1)*(H+1))*(p+ps.length) :=
    perBand d o free eh b
  have := Nat.mul_le_mul_left (j+1) upper
  omega

theorem general (sys : Feasible true n p p T) (eh : EH n p H)
    (space : min n p ≤ 2^j) :
    T ≤ 264*(j+1)*((H+1)*(H+1))*p := by
  obtain ⟨_,_,_,_,_,_,_,o,D,free,rfl,rfl,rfl⟩ := sys
  apply Nat.le_trans (allSizes D o (uncap D free) eh space)
  apply Nat.le_of_eq
  rw [← Nat.two_mul,show 264 = 2*66*2 by rfl]
  ac_rfl

end Bridge.Clean.Hop
