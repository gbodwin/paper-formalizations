import Joint
namespace BH.Source
open MeasureTheory Finset
open Classical

abbrev ChSpace (m k : ℕ) := Space m (Fin (k+1))

def indexAt (m k : ℕ) := draws m (fun i : Fin (k+1) => i.val)

noncomputable def choice (x y : ℕ → ℝ) (j t : ℕ) : Point :=
  if t < j then (x (t+1)-x t,y (t+1)-y t) else 0

noncomputable def chordSteps (m k : ℕ) (x y : ℕ → ℝ) (ω : ChSpace m k) : Step :=
  fun j i => choice x y j (indexAt m k i ω)

variable {m k : ℕ}
theorem index_bound (i : ℕ) (w : ChSpace m k) : indexAt m k i w < k+1 :=
  (w (pick m i)).isLt

theorem ordered_chords (x y : ℕ → ℝ) (up : ∀ t < k+1, y t < y (t+1))
    (ω : ChSpace m k) : Ordered (chordSteps m k x y ω) := by
  intro j l hj i
  have h := up _ (index_bound i ω)
  unfold chordSteps choice
  by_cases hj' : indexAt m k i ω < j
  · simp [hj',lt_of_lt_of_le hj' hj]
  by_cases hl : indexAt m k i ω < l
  · simp only [hj',hl,↓reduceIte,Prod.snd_zero]
    exact ⟨sub_nonneg.mpr h.le,fun eq => False.elim ((sub_pos.mpr h).ne eq)⟩
  simp [hj',hl]

theorem chord_diff (x y : ℕ → ℝ) (a b : Label) (ab : a.1 < b.1)
    (ω : ChSpace m k) (i : ℕ) :
    diff (chordSteps m k x y ω) a b (i+1) = diff (chordSteps m k x y ω) a b i +
      (if decide (indexAt m k i ω < a.1) ≠ decide (indexAt m k i ω < b.1)
       then y (indexAt m k i ω+1) - y (indexAt m k i ω) else 0) := by
  rw [diff_next]
  unfold chordSteps choice
  by_cases ha : indexAt m k i ω < a.1
  · simp [ha,lt_trans ha ab]
  by_cases hb : indexAt m k i ω < b.1 <;> simp [ha,hb]

theorem lemma11_product (m k n : ℕ) (hn : 3 ≤ n) (x y : ℕ → ℝ)
    (up : ∀ t < k+1, y t < y (t+1)) (a b : Label)
    (ab : a.1 < b.1) (bk : b.1 < k+2) :
    (law m (uniformFin k)).real {w | 8*(k+2:ℝ)*Real.log n / ((b.1:ℝ)-a.1) <
      (common (verts (chordSteps m k x y w) (m+1)) a b:ℝ)} ≤ 1/(n:ℝ)^8 := by
  let F := chordSteps m k x y
  let D := fun i ω => diff (F ω) a b i
  let S := fun w => hits D (m+1) w
  have h := lemma11 (law m (uniformFin k)) (indexAt m k) a.1 b.1 (k+2) ab bk y
    (by simpa using up) D (m+1) n (by exact_mod_cast hn)
    (by intros; simp [D,diff,track]) (fun _ => (Set.toFinite _).measurableSet)
    (fun i w => chord_diff x y a b ab w i)
    (fun i w => by simpa using index_bound i w)
    (by
      intro i hi A hA B hB
      have c := fresh_index (m:=m) (k:=k) (i:=i) (by omega) A hA B (by simpa using hB)
      rw [show (↑(k+2:ℕ):ℝ)-1 = k+1 by push_cast; ring]
      exact c)
    S (fun _ => Finset.Subset.refl _)
  push_cast at h
  apply le_trans _ h
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro w hw
  simp only [Set.mem_ofPred_eq] at hw ⊢
  exact lt_of_lt_of_le hw (Nat.cast_le.mpr (meet_hits F (m+1) a b w))

theorem chord_joint (m k n : ℕ) (hn : 3 ≤ n) (x y : ℕ → ℝ)
    (up : ∀ t < k+1, y t < y (t+1)) (I : Finset Label) (size : I.card ≤ n^2)
    (idx : ∀ a ∈ I, a.1 < k+2) :
    (law m (uniformFin k)).real {w | ¬ Regular (chordSteps m k x y w) (m+1) n (k+2) I}
        ≤ 1/(n:ℝ)^4 := by
  apply joint _ _ _ _ _ hn _ size
  intro a _ b hb ab
  apply le_trans _ (lemma11_product m k n hn x y up a b ab (idx b hb))
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro w hw
  have bad : ¬ Small (chordSteps m k x y w) (m+1) n (k+2) a b := hw
  unfold Small at bad
  push Not at bad
  push_cast at bad
  exact bad.2

end BH.Source
