import Spanning.WorkScale

namespace Spanning.Scan
open Color Multi Finset
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {n : ℕ} {G : Graph (Vertex n)} {s d : K}

def entries (G : Graph (Vertex n)) (m : Mode) (a : Axis G (base m n) → Rows n)
    (u : Axis G (base m n) → Choices n) :=
  ∑ i, load G (a i) (ellAt G (base m n) i) (100*Nat.clog 2 n) (u i).1

def readsLimit (n : ℕ) (d δ s : K) :=
  ((Nat.clog 2 n:K)+1)*oneLimit n (100*Nat.clog 2 n) d δ s

theorem all_scales (hn : 2 ≤ n) (sp : 0 ≤ s) (root : s^2 = d)
    (avg : (volume G:K) = n*d) (m : Mode)
    {a : Axis G (base m n) → Rows n} {u : Axis G (base m n) → Choices n}
    (ok : Efficient G m a u) :
    (entries G m a u:K) ≤ readsLimit n d (delta G hn (base m n)) s := by
  let b := base m n
  let D := delta G hn b
  let j := 100*Nat.clog 2 n
  have dp : (0:K) < D := by exact_mod_cast (delta_range G hn m).1
  have le : (Fintype.card (Axis G b):K) ≤ (Nat.clog 2 n:K)+1 := by
    exact_mod_cast axis_count G b
  have jp : 0 < j := Nat.mul_pos (by decide) (Nat.clog_pos (by decide) hn)
  have dn : 0 ≤ d := root ▸ sq_nonneg s
  have t : 0 ≤ oneLimit n j d (D:K) s := by
    have p := le_min (div_nonneg dn dp.le) sp
    unfold oneLimit
    positivity
  rw [entries,Nat.cast_sum]
  apply le_trans _ (mul_le_mul_of_nonneg_right le t)
  rw [← card_univ,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i _
  have scale : (D:K) ≤ 2*(ellAt G b i:K) := by
    exact_mod_cast lower (cutoff_threshold G hn b) i
  exact timely_bound (by omega) (positive (base_spec m hn).1 i) jp dp scale sp root avg (ok i)

open Classical in
/-- Joint size, stretch and assignment access bound, including the
random-order branch. Preparatory sampling and dictionary work are separate. -/
theorem access_joint (simpG : Simple G) (hn : 2 ≤ n) (sp : 0 ≤ s) (root : s^2 = d)
    (avg : (volume G:K) = n*d) (m : Mode) (r : ℕ) :
    let E := tapes G m r
    let δ := delta G hn (base m n)
    E.Nonempty ∧ n^94*(E.filter fun z =>
      ¬(property G hn m r (answerAt G hn m r z.1 z.2) ∧
         (entries G m z.1 z.2 : K) ≤ readsLimit n d δ s)).card ≤ E.card := by
  intro E δ
  refine ⟨(random_orders simpG hn m r).1,le_trans ?_ (assignments_joint simpG hn m r)⟩
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro z hz
  obtain ⟨leg,no⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨leg,fun t => no ⟨t.1,all_scales hn sp root avg m t.2⟩⟩

end Spanning.Scan
