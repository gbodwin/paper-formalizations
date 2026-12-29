import PublicGoods.RangeJob
set_option autoImplicit false
namespace PublicGoods.Exact.Bits
namespace Work

abbrev Test := Bool × ℕ
abbrev Value := ℚ × ℕ
def all {n : ℕ} (p : Fin n → Test) : Test :=
  (decide (∀ i, (p i).1 = true),∑ i, (p i).2)
def both (a b : Test) : Test := (a.1 && b.1,a.2+b.2)
def le (a b : Value) : Test := (decide (a.1 ≤ b.1),a.2+b.2+1)
def eq (a b : Value) : Test := (decide (a.1 = b.1),a.2+b.2+1)
def scalar (a : ℚ) : Value := (a,0)
def plus (a b : Value) : Value := (a.1+b.1,a.2+b.2+1)
def times (a b : ℚ) : Value := (a*b,1)
def total {n : ℕ} (v : Fin n → Value) : Value := (∑ i, (v i).1,∑ i, ((v i).2+1))
def size (b : ℕ) (q : ℚ) : Test := (decide (Small b q),1)
infixr:35 " &&&ₜ " => both

variable {d b : ℕ} {L : Job d}

def measured (b : ℕ) (L : Job d) (t : Ticket L) : Test :=
  let cap := ticketWidth d L.length b
  (size cap t.z &&&ₜ all (fun i => size cap (t.x i)) &&&ₜ all (fun i => size cap (t.w i)) &&&ₜ
    all (fun j => size cap (t.u j))) &&&ₜ
  all (fun j => le (scalar 0) (scalar (t.x j)) &&&ₜ le (scalar (t.x j)) (scalar 1)) &&&ₜ
  all (fun i => le (times (L.get i).1 t.z) (plus (scalar (L.get i).2.bias)
    (total fun j => times ((L.get i).2.coeff j) (t.x j)))) &&&ₜ
  all (fun i => le (scalar 0) (scalar (t.w i))) &&&ₜ
  all (fun j => le (scalar 0) (scalar (t.u j))) &&&ₜ
  eq (total fun i => times (t.w i) (L.get i).1) (scalar 1) &&&ₜ
  all (fun j => le (total fun i => times (t.w i) ((L.get i).2.coeff j)) (scalar (t.u j))) &&&ₜ
  le (plus (total fun i => times (t.w i) (L.get i).2.bias) (total fun j => scalar (t.u j))) (scalar t.z)

theorem measured_check (L : Job d) (t : Ticket L) :
    (measured b L t).1 = shortCheck b L t := by
  apply Bool.eq_iff_iff.mpr
  have ha {n : ℕ} (p : Fin n → Test) : (all p).1 = true ↔ ∀ i, (p i).1 = true :=
    ⟨of_decide_eq_true,decide_eq_true⟩
  have hb (a b : Test) : (both a b).1 = true ↔ a.1 = true ∧ b.1 = true := Bool.and_eq_true_iff
  have he (a b : Value) : (eq a b).1 = true ↔ a.1 = b.1 := ⟨of_decide_eq_true,decide_eq_true⟩
  have hl (a b : Value) : (le a b).1 = true ↔ a.1 ≤ b.1 := ⟨of_decide_eq_true,decide_eq_true⟩
  have hs (h : ℕ) (q : ℚ) : (size h q).1 = true ↔ Small h q := ⟨of_decide_eq_true,decide_eq_true⟩
  rw [shortCheck,Bool.and_eq_true_iff,checkLP,decide_eq_true_eq,decide_eq_true_eq]
  simp only [measured,hb,ha,he,hl,hs]
  rfl

theorem measured_cost (L : Job d) (t : Ticket L) :
    (measured b L t).2 = compareCost d L.length := by
  simp [measured,both,all,size,le,eq,total,scalar,times,plus,compareCost]
  ring

theorem work_bound (L : Job d) (t : Ticket L) :
    (measured b L t).2 ≤ 12*(L.length+1)*(d+1) := by
  rw [measured_cost]
  exact compareCost_bound _ _

theorem partial_primal {t : Ticket L} (hl : light L b) {h : ℕ} (ht : AllFields (Small h) t)
    (i : Id L) (s : Finset (Fin d)) :
    Small (b+h) ((L.get i).1*t.z) ∧
    Small (b + partialWidth d b h + 1)
      ((L.get i).2.bias + ∑ j ∈ s, (L.get i).2.coeff j*t.x j) := by
  obtain ⟨ha,hb,hc⟩ := hl _ (L.get_mem i)
  exact ⟨ha.mul ht.1,hb.add (dot_prefix s hc ht.2.1)⟩

theorem partial_dual {t : Ticket L} (hl : light L b) {h : ℕ} (ht : AllFields (Small h) t)
    (s : Finset (Id L)) (r : Finset (Fin d)) :
    Small (partialWidth L.length h b) (∑ i ∈ s, t.w i * (L.get i).1) ∧
    (∀ j, Small (partialWidth L.length h b) (∑ i ∈ s, t.w i * (L.get i).2.coeff j)) ∧
    Small (partialWidth L.length h b + d*(h+1)+1)
      ((∑ i ∈ s, t.w i * (L.get i).2.bias)+(∑ j ∈ r, t.u j)) := by
  have a (i : Id L) := hl _ (L.get_mem i)
  exact ⟨dot_prefix s ht.2.2.1 (fun i => (a i).1),
    fun j => dot_prefix s ht.2.2.1 (fun i => (a i).2.2 j),
    (dot_prefix s ht.2.2.1 (fun i => (a i).2.1)).add ((Small.total r _ (fun i _ => ht.2.2.2 i)).mono
      (Nat.mul_le_mul_right _ (by simpa using r.card_le_univ)))⟩
end Work
end PublicGoods.Exact.Bits
