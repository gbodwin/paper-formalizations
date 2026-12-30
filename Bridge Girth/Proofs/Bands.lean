import OneSide
set_option autoImplicit false
namespace Bridge.Clean
variable {X P V : Type} {s : Rows P V} {ps : List P} {vs : List V} {E : Edge P V}

theorem fixedRow (s : Rows P V) (H : P → Prop) {q : P} (hq : H q) :
    mass (select s (fun x => H x.1)) Prod.fst q = mass s Prod.fst q := by
  unfold mass count select
  rw [List.filter_filter]
  congr 1
  apply List.filter_congr
  intro x _
  by_cases eq : x.1 = q
  · simp [eq,hq]
  · simp [eq]

theorem Data.rowBound (d : Data E s ps vs) (q : P) : mass s Prod.fst q ≤ vs.length := by
  apply cardMap (f := Prod.snd) (sub.nodup d.nd) vs
  · intro x hx; exact d.col x (sel.mp hx).1
  · intro x hx y hy eq
    exact Prod.ext ((sel.mp hx).2.trans (sel.mp hy).2.symm) eq

def band (s : Rows P V) (a : Nat) (q : P) :=
  a ≤ mass s Prod.fst q ∧ mass s Prod.fst q < 2*a

theorem Data.bandExtract (d : Data E s ps vs) (pos : 0 < s.length) {a B : Nat}
    (big : s.length ≤ B * count s (fun x => band s a x.1)) :
    Extraction E s ps.length vs.length (B*4) := by
  let l := select ps (band s a)
  let t := select s (fun x => band s a x.1)
  have lo : l.length * a ≤ t.length := by
    apply minimum t Prod.fst l a (sub.nodup d.labels)
    intro q hq
    have := (sel.mp hq).2
    rw [fixedRow s (band s a) this]
    exact this.1
  have ht : 0 < t.length := by
    change s.length ≤ B*t.length at big
    by_cases e : t.length = 0
    · rw [e,Nat.mul_zero] at big; omega
    · omega
  refine d.extract (t := t) (l := l) sub sub (fun x hx =>
    sel.mpr ⟨d.row x (sel.mp hx).1,(sel.mp hx).2⟩) ht big ?_
  intro q hq
  have mem := (sel.mp hq).2
  rw [fixedRow s (band s a) mem]
  have le := Nat.mul_le_mul_left l.length (Nat.le_of_lt mem.2)
  rw [Nat.mul_left_comm] at le
  omega

/-- Dyadic pigeonhole on an arbitrary list of weights. -/
theorem interval (s : List X) (w : X → Nat) (a j : Nat) :
    ∃ b, count s (fun x => a ≤ w x ∧ w x < a*2^j) ≤
      j * count s (fun x => b ≤ w x ∧ w x < 2*b) := by
  induction j with
  | zero => exact ⟨a,by simp [count,select]⟩
  | succ j ih =>
    obtain ⟨b,ih⟩ := ih
    let c := a*2^j
    let low := fun x => a ≤ w x ∧ w x < c
    let high := fun x => c ≤ w x ∧ w x < 2*c
    let both := fun x => a ≤ w x ∧ w x < a*2^(j+1)
    let mid := fun x => b ≤ w x ∧ w x < 2*b
    have sum : count s both ≤ count s low + count s high := by
      have split := part (select s both) (fun x => w x < c)
      have l : count (select s both) (fun x => w x < c) ≤ count s low :=
        Nat.le_trans (weaker (Q := low) (fun x h e => ⟨(sel.mp h).2.1,e⟩)) (mono sub)
      have h : count (select s both) (fun x => ¬ w x < c) ≤ count s high := by
        refine Nat.le_trans (weaker (Q := high) ?_) (mono sub)
        intro x hx e
        have step := (sel.mp hx).2.2
        rw [Nat.pow_succ,← Nat.mul_assoc,Nat.mul_comm _ 2] at step
        exact ⟨Nat.le_of_not_lt e,step⟩
      change _ + _ = count s both at split
      omega
    change count s low ≤ j * count s mid at ih
    by_cases le : count s high ≤ count s mid
    · refine ⟨b,?_⟩
      change count s both ≤ (j+1)*count s mid
      rw [Nat.succ_mul]; omega
    · refine ⟨c,?_⟩
      change count s both ≤ (j+1)*count s high
      have := Nat.mul_le_mul_left j (Nat.le_of_not_ge le)
      rw [Nat.succ_mul]; omega

theorem Data.logarithmic (d : Data E s ps vs) (pos : 0 < s.length)
    (j : Nat) (space : min vs.length ps.length ≤ 2^j) :
    Extraction E s ps.length vs.length ((2*(j+1))*4) := by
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
  apply d.bandExtract pos (a := b)
  rw [Nat.mul_assoc]
  change s.length ≤ 2*((j+1)*count s (fun x => b ≤ w x ∧ w x < 2*b))
  omega
end Bridge.Clean
