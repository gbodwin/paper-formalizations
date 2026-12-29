import Spanning.KCollect

namespace Spanning.CertRead
open Memory Sampling Sampling.Machine Memory.Bounds Random Finset
variable {n L R f m : ℕ} {A : Type} {I : Input n} {a : Frame n L} {o : Order n}
  {s : State (Vertex n)} {M : Machine n}

theorem avg_add {B : Type} (E : Finset B) (live : E.Nonempty) (u v : B → ℚ) (d : ℚ)
    (le : ∀ i ∈ E, u i ≤ v i + d) :
    (∑ i ∈ E, u i) / E.card ≤ (∑ i ∈ E, v i) / E.card + d := by
  have p : (0:ℚ) < E.card := by exact_mod_cast card_pos.mpr live
  apply (div_le_div_of_nonneg_right (sum_le_sum le) p.le).trans
  rw [sum_add_distrib,add_div,sum_const,nsmul_eq_mul,mul_div_cancel_left₀ _ p.ne']

def err (n : ℕ) : ℚ := 1/(n:ℚ)^100

theorem collect_law (h : Limits n L R) (yes : a.b < L)
    (z : Built I o a.b f a.cells a.heap M s) (live : (State.pool I.graph s a.b).Nonempty)
    (P : A → Prop) [DecidablePred P] (d : ℚ)
    (next : (Fin m → Edge n) → Op L A) (g : (Fin m → Edge n) → ℚ)
    (tail : ∀ w ∈ tapes (State.pool I.graph s a.b) m, (next w).loss P ≤ g w + d) :
    let E := tapes (State.pool I.graph s a.b) m
    (collect a o.base I m next).loss P ≤ (∑ w ∈ E, g w) / E.card + d + m*err n := by
  let b := actual z.valid.data.group h.basic.2.2.1 live
  change (collect a o.base I m next).loss P ≤ b.average m g + d + m*err n
  induction m with
  | zero =>
    rw [Lottery.empty_average,collect,Nat.cast_zero,zero_mul,add_zero]
    exact tail _ (Fintype.mem_piFinset.mpr fun i => Fin.elim0 i)
  | succ m ih =>
    let q : Option (Edge n) → ℚ := fun e =>
      match e with
      | none => 1
      | some x => (collect a o.base I m (fun w => next (Lottery.push x w))).loss P
    have nonneg : ∀ e, 0 ≤ q e := by
      intro e
      cases e
      · exact zero_le_one
      · exact Op.nonneg _ _
    have t := (Single.one_sample h z.safe yes (Register.decode_rep _ _) z.model z.valid live).2.2
      q nonneg rfl
    have eq : (collect a o.base I (m+1) next).loss P =
        average (fun x => q (sample a o.base I x).1) := by
      rw [collect,Op.loss]
      apply average_congr
      intro x
      simp only [Op.loss]
      cases (sample a o.base I x).1 <;> rfl
    rw [eq,Lottery.split_average]
    apply t.trans
    have e : b.avg (fun x => q (some x)) ≤
        b.avg (fun x => b.average m (fun w => g (Lottery.push x w))) + (d+m*err n) := by
      apply avg_add _ live
      intro x hx
      rw [← add_assoc]
      exact ih _ _ (fun w hw => tail _ (Lottery.in_tape.mpr ⟨hx,hw⟩))
    apply (add_le_add_left e (err n)).trans
    rw [Nat.cast_succ]
    exact le_of_eq (by ring)

end Spanning.CertRead
