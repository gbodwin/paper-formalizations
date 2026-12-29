import WTBuild
import WTScore
open Finset
namespace GraphRegularity.WT
open Machine Cost GraphRegularity.Dynamic Algorithmic
variable {V : Type} [Fintype V] [DecidableEq V] {n r a c q : ℕ}

def width (n a : ℕ) := a+(1+2*n*n)
def perSlot (n a : ℕ) :=
  perNode n n (width n a) + (n+1+scanCharge n (width n a))
def limit (n a c q : ℕ) :=
  DPTime.bound n c q 0 0 (perSlot n a)

variable (e : Fin n ≃ V) (B : V × V → ℚ) (ok : ℕ → Bool) (b : Bool)
variable (w : V → ℚ) (C : Fin r → Cut V)
def run (a d : ℕ) (t : Dynamic.Tree V) : Timed (Row n) :=
  let x := buildRows e w C d (width n a) t
  let y := walk e B b (width n a) ok x.1.2
  (y.1,x.2+y.2)

omit [Fintype V] [DecidableEq V] in
theorem sep {x : ℕ} (v : V) (h : x ≤ 2*n*DPTime.charge (DPTime.ceiling n c q)*perSlot n a) :
    x ≤ limit n a c q := by
  let f : Ratio.Solver V := fun _ _ => {v}
  have comp := DPTime.composition (R := (f,DPTime.schedule n c q 0))
    (n := n) (c := c) (q := q) (d := 0) le_rfl 0 (perSlot n a)
  simp only [DPTime.cost,DPTime.schedule,DPTime.poly,zero_add,zero_mul,add_zero] at comp
  rw [mul_comm] at h
  exact h.trans comp

omit [Fintype V] [DecidableEq V] in
theorem width_ok (a : ℕ) (hr : r ≤ n) {t : Dynamic.Tree V} (hh : height t ≤ Nat.clog 2 n) :
    resolution r (height t) ≤ width n a := by
  have h : Nat.clog 2 n ≤ n := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := n)).le
  apply le_trans _ (Nat.le_add_left _ a)
  exact Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left _ hr) (hh.trans h)) _

theorem per_le (a : ℕ) (hr : r ≤ n) : perNode n r a ≤ perNode n n a := by
  unfold perNode keyCharge
  gcongr

theorem scan_room {m k : ℕ} (h : k ≤ m) :
    n+1+k*scanCharge n a ≤ (n+1+scanCharge n a)*DPTime.charge m := by
  have sl : k ≤ DPTime.charge m :=
    (h.trans (Nat.le_add_right m 2)).trans (Nat.le_self_pow (by decide) _)
  rw [add_mul,mul_comm k]
  exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (by unfold DPTime.charge; positivity))
    (Nat.mul_le_mul_left _ sl)

variable (E : Fin (Fintype.card V) ≃ V)
theorem solved (hb : ∀ p, Bits a (B p:ℝ)) (hw : ∀ i, Bits a (w i:ℝ))
    (hr : 0 < r) (hn : r ≤ Fintype.card V) (hc : r ≤ c*q^2)
    (t : Dynamic.Tree V) (ht : Valid t) (hu : nodes t = univ)
    (hh : height t ≤ Nat.clog 2 (Fintype.card V)) :
    let d := resolution r (height t)
    let u := run E B ok b w C a d t
    u.1 = encode E (TableRun.solve B ok b w C d t).1 ∧ u.2 ≤ limit (Fintype.card V) a c q := by
  intro d u
  let N := Fintype.card V
  have pa : a ≤ width N a := Nat.le_add_right _ _
  have hw' := fun i => (hw i).mono pa
  have hb' := fun p => (hb p).mono pa
  have hd : d ≤ width N a := width_ok a hn hh
  have p := TableRun.pairs_bound w C hr hc hh
  have bd := tree_bound E w C d hw' hd p t ht
  rw [hu,card_univ] at bd
  have eq := rows_eq E w C d hw' hd t
  obtain ⟨val,tm⟩ := walk_ok E B b hb' ok (TableRun.build w C d t).1
  unfold u run
  dsimp only
  rw [eq]
  refine ⟨val,?_⟩
  have s := tm.trans (scan_room (self_bound (p t t)))
  have npos : 0 < N := hr.trans_le hn
  have v := Fintype.card_pos_iff.mp npos
  obtain ⟨v⟩ := v
  apply sep v
  rw [perSlot,mul_add]
  apply Nat.add_le_add
  · apply (Nat.le_add_right _ _).trans
    apply bd.trans
    rw [mul_assoc (2*Fintype.card V), mul_comm (DPTime.charge _)]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (per_le _ hn))
  · rw [mul_assoc,mul_comm (DPTime.charge _)]
    exact s.trans (Nat.le_mul_of_pos_left _ (by positivity))

end GraphRegularity.WT
