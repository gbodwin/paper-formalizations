import Spanning.FiniteOracle

namespace Spanning.Memory.Register
open Sampling Sampling.Machine Bounds Random CPU
variable {n L b f R : ℕ} {a : Live (Vertex n)} {H : RAM.Heap} {A : Type} {I : Input n}

/-- Every reachable draw is supplied with a machine word.
Lists are sampled at their true length. Coin branches need only
be followed for return values strictly below the requested bound. -/
def Legal (I : Input n) (L : ℕ) : Meter n A → Prop
| .halt _ => True
| .visit _ p => Legal I L p
| .coin m _ p => Fits L m ∧ ∀ x < m, Legal I L (p x)
| .listAt x m _ p => m = I.degree x ∧ Fits L m ∧ ∀ e, Legal I L (p e)

theorem legal_toss {m : ℕ} {p : ℕ → Meter n A} (bound : Fits L m)
    (h : ∀ x < m, Legal I L (p x)) : Legal I L (Meter.toss m p) := by
  unfold Meter.toss
  split
  · exact ⟨bound,h⟩
  · trivial

theorem legal_item {v : Vertex n} {p : Edge n → Meter n A} (lim : Limits n L R)
    (h : ∀ e, Legal I L (p e)) : Legal I L (Meter.item v (I.degree v) p) := by
  unfold Meter.item
  split
  · exact ⟨rfl,smaller (within lim).1 (I.degree_small v).le,h⟩
  · trivial

theorem legal_row {p : ℕ → Meter n A} (s : Space n L) (z : Safe a H b L f)
    (h : ∀ i < L, Legal I L (p i)) : Legal I L (chooseRow a L p) := by
  unfold chooseRow
  rw [Legal]
  apply legal_toss (prefix_cap z s 0 le_rfl)
  intro x hx
  rw [(header_spec _ _ _).1,scan_eq] at hx
  obtain ⟨i,t,u,_⟩ := scan_live (x := x) (w := weightsAt a.index) (L := L) hx
  rw [Legal,(header_spec _ _ _).1,u]
  exact h i t

theorem legal_attempt {p : Edge n → Meter n A} {u v : Meter n A} (lim : Limits n L R)
    (z : Safe a H b L f) {i : ℕ} (small : i < L)
    (h : ∀ e, Legal I L (p e)) (retry : Legal I L u) (restart : Legal I L v) :
    Legal I L (attemptRow a I.degree b i p u v) := by
  unfold attemptRow
  dsimp only [load]
  rw [Legal]
  apply legal_toss (smaller (within lim).1 (z.live.rows.counts i))
  intro j _
  rw [Legal]
  apply legal_toss (smaller (space lim).shift
    (Nat.pow_le_pow_right (by decide) (small.trans_le (Nat.le_add_right L L))))
  intro y _
  rw [Legal]
  by_cases zq : y < I.degree ((a.index i).slot j)
  · rw [ite_eq_left zq,Legal]
    apply legal_item lim
    intro e
    rw [Legal]
    apply legal_toss
    · apply smaller (within lim).1
      simp only [multiplicity,seq_val,test,CPU.add]
      have t := lim.nLarge
      split <;> split <;> omega
    · intro k _
      rw [Legal]
      split
      · exact h e
      · exact restart
  · rw [ite_eq_right zq]
    exact retry

end Spanning.Memory.Register
