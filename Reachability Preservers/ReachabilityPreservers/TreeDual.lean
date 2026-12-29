import ReachabilityPreservers.TreePrimal
namespace ReachabilityPreservers.MDGC
open Finset

abbrev Item (V : Type*) := (V × V) × Bool
abbrev Weight (V : Type*) := Item V → ℚ

/-- Parameters in rational coordinates. share divides each request's reward
between endpoints. pass divides each fork's price between its two bounds.
Addresses are reversed, with false for a gate or the left branch. -/
structure Prices (V : Type*) where
  reward : ℚ
  share : V × V → ℚ
  pass : List Bool → Weight V

def clip (x : ℚ) := min 1 (max 0 x)

theorem clips (x : ℚ) : 0 ≤ clip x ∧ clip x ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

variable {V : Type*} [LinearOrder V] {t u : Tree V} {Q : Graph V}
  {w : Weight V} {p : ℚ} {a : List Bool}

def Prices.initial (z : Prices V) (i : Item V) :=
  z.reward * (if i.2 then 1-clip (z.share i.1) else clip (z.share i.1))

def Prices.next (z : Prices V) (a : List Bool) (w : Weight V) (i : Item V) :=
  w i * clip (z.pass a i)

omit [LinearOrder V] in
theorem initial_ok {z : Prices V} (hz : 0 ≤ z.reward) (i : Item V) : 0 ≤ z.initial i := by
  apply mul_nonneg hz
  split
  · exact sub_nonneg.mpr (clips _).2
  exact (clips _).1

omit [LinearOrder V] in
theorem price_next (z : Prices V) (a : List Bool) (h : ∀ i, 0 ≤ w i) (i : Item V) :
    0 ≤ z.next a w i ∧ z.next a w i ≤ w i :=
  ⟨mul_nonneg (h i) (clips _).1,mul_le_of_le_one_right (h i) (clips _).2⟩

def credit (Q : Graph V) (p : ℚ) (t : Tree V) (w : Weight V) :=
  ∑ i ∈ items Q, w i * load (key i) p t

/-- An upper bound per unit of incoming capacity on credit minus bill. -/
def Prices.fee (z : Prices V) (Q : Graph V) (w : Weight V) (a : List Bool) : Tree V → ℚ
  | .nil => 0
  | .leaf g => ∑ i ∈ items Q, if key i = g then w i else 0
  | .gate E _ t => max 0 (z.fee Q w (false::a) t - E.card)
  | .fork l r =>
    let v := z.next a w
    (∑ i ∈ items Q, (w i - v i)) +
      z.fee Q v (false::a) l + z.fee Q v (true::a) r

theorem split_credit (z : Prices V) (Q : Graph V) (a : List Bool) (h : ∀ i, 0 ≤ w i)
    (l r : Tree V) (p : ℚ) :
    let v := z.next a w
    credit Q p (.fork l r) w ≤ (∑ i ∈ items Q, (w i - v i))*p +
      credit Q p l v + credit Q p r v := by
  intro v
  rw [credit,credit,credit,sum_mul,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  obtain ⟨x,y⟩ := price_next z a h i
  let L := load (key i) p l
  let R := load (key i) p r
  let m := min p (L+R)
  calc
    _ = (w i-v i)*m + v i*m := by change w i*m = _; ring
    _ ≤ (w i-v i)*p + v i*(L+R) := add_le_add
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (sub_nonneg.mpr y))
      (mul_le_mul_of_nonneg_left (min_le_right _ _) x)
    _ = _ := by rw [mul_add,← add_assoc]

theorem fee_bound (z : Prices V) (Q : Graph V) (hp : 0 ≤ p) (h : nested p t)
    (hw : ∀ i, 0 ≤ w i) (a : List Bool) :
    credit Q p t w ≤ bill t + z.fee Q w a (shape t)*p := by
  induction t generalizing a w p with
  | nil => simp [credit,load,shape,bill,Prices.fee]
  | leaf g =>
    rw [credit,bill,shape,Prices.fee,zero_add,sum_mul]
    apply le_of_eq
    apply sum_congr rfl
    intro i _
    by_cases e : key i = g <;> simp [load,e]
  | gate E q t ih =>
    obtain ⟨u,l,m⟩ := h
    let f := z.fee Q w (false::a) (shape t)
    have y := ih u m hw (false::a)
    rw [bill,shape,Prices.fee]
    change credit Q q t w ≤ _
    calc
      _ ≤ bill t + f*q := y
      _ = q*E.card + bill t + (f-E.card)*q := by ring
      _ ≤ _ := add_le_add le_rfl ((mul_le_mul_of_nonneg_right (le_max_right 0 _) u).trans
        (mul_le_mul_of_nonneg_left l (le_max_left _ _)))
  | fork l r i j =>
    have v := fun b => (price_next z a hw b).1
    have left := i hp h.1 v (false::a)
    have right := j hp h.2 v (true::a)
    refine (split_credit z Q a hw l r p).trans ?_
    rw [bill,shape,Prices.fee]
    exact (add_le_add (add_le_add le_rfl left) right).trans (le_of_eq (by ring))

def Prices.amount (z : Prices V) (Q : Graph V) (u : Tree V) :=
  z.reward - z.fee Q z.initial [] u

theorem credit_normalized {z : Prices V} (hz : 0 ≤ z.reward) (norm : 1 ≤ funds t Q) :
    z.reward ≤ credit Q 1 t z.initial := by
  apply (le_mul_of_one_le_right hz norm).trans
  rw [funds,mul_sum,credit,split_pair]
  apply sum_le_sum
  intro i _
  let L := load (false,i.1) 1 t
  let R := load (true,i.2) 1 t
  let x := z.initial (i,false)
  let y := z.initial (i,true)
  have e : z.reward = x+y := by
    change z.reward = z.reward * clip (z.share i) + z.reward * (1-clip (z.share i))
    ring
  change z.reward*min L R ≤ x*L + y*R
  rw [e,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) (initial_ok hz _))
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (initial_ok hz _))

theorem dual_bound {z : Prices V} (hz : 0 ≤ z.reward) (f : Feasible u t Q) :
    z.amount Q u ≤ bill t := by
  obtain ⟨e,h,n⟩ := f
  have k := (credit_normalized hz n).trans (fee_bound z Q zero_le_one h (initial_ok hz) [])
  rw [e,mul_one] at k
  exact sub_le_iff_le_add.mpr k

variable {z : Prices V}

def treeCheck (u t : Tree V) (Q : Graph V) (z : Prices V) : Bool :=
  treePrimal u t Q && decide (0 ≤ z.reward ∧ bill t = z.amount Q u)

theorem tree_optimal (ok : treeCheck u t Q z = true) : Optimal u t Q := by
  simp only [treeCheck,Bool.and_eq_true,treePrimal_iff,decide_eq_true_eq] at ok
  exact ⟨ok.1,fun _ m => ok.2.2.le.trans (dual_bound ok.2.1 m)⟩

def treeAccept (u t : Tree V) (Q : Graph V) (z : Prices V) : Bool :=
  (templateOK t u && decide (funds u Q < 1)) || treeCheck u t Q z

theorem tree_sound (ok : treeAccept u t Q z = true) :
    shape t = u ∧ nested 1 t ∧ ((∃ y, Feasible u y Q) → Optimal u t Q) := by
  simp only [treeAccept,Bool.or_eq_true,Bool.and_eq_true,template_iff,decide_eq_true_eq] at ok
  rcases ok with ⟨⟨e,n⟩,m⟩|b
  · exact ⟨e,n,fun h => (m.not_ge ((can_tree e).mp h)).elim⟩
  have a := tree_optimal b
  exact ⟨a.1.1,a.1.2.1,fun _ => a⟩
end ReachabilityPreservers.MDGC
