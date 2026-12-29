import Search
namespace Sketch
open Notes
variable {m n : ℕ}

structure Result (m n : ℕ) where
  index : ℕ
  sketch : Q m n
  tests : ℕ

def work (m n : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => work m n f i + price m n (f (steps f i))

def loop (A : Q m n) (e : ℚ) (f : ℕ → ℕ) : ℕ → ℕ → Q m n → Result m n
  | 0, i, B => ⟨i,B,0⟩
  | fuel+1, i, B =>
    let v := oracle (A-B) (f (steps f i))
    if dot v.1 v.1 ≤ e^2 * dot A A then ⟨i,B,v.2⟩
    else
      let t := loop A e f fuel (i+1) (B+v.1)
      ⟨t.index,t.sketch,v.2 + t.tests⟩

def solve (A : Q m n) (e : ℚ) (f : ℕ → ℕ) :=
  loop A e f (⌊1/e^2⌋₊ + 1) 0 0

def Spec (A : Q m n) (e : ℚ) (f : ℕ → ℕ) (i : ℕ) (t : Result m n) : Prop :=
  (t.index:ℝ) < 1 / (e:ℝ)^2 ∧ Cut (steps f t.index) (embed t.sketch) ∧
  topCut (f (steps f t.index)) (embed A - embed t.sketch) ≤ (e:ℝ) * F (embed A) ∧
  work m n f i + t.tests = work m n f (t.index+1)

theorem loop_spec (A : Q m n) {e : ℚ} (he : 0 < (e:ℝ)) (f : ℕ → ℕ)
    (fuel i : ℕ) (B : Q m n) (hf : 1/(e:ℝ)^2 ≤ ((i+fuel : ℕ):ℝ))
    (hc : Cut (steps f i) (embed B))
    (hb : i = 0 ∧ embed B = 0 ∨
      (g m n).dot (embed A - embed B) (embed A - embed B) +
      i * ((e:ℝ)^2 * (g m n).dot (embed A) (embed A)) < (g m n).dot (embed A) (embed A)) :
    Spec A e f i (loop A e f fuel i B) := by
  induction fuel generalizing i B
  all_goals
    have hi : (i:ℝ) < 1 / (e:ℝ)^2 := by
      rcases hb with ⟨rfl,_⟩ | hl
      · simp [sq_pos_of_pos he]
      apply (lt_div_iff₀ (sq_pos_of_pos he)).mpr
      by_contra! bad
      nlinarith [(g m n).nn (embed A - embed B),
        mul_le_mul_of_nonneg_right bad ((g m n).nn (embed A))]
  case zero => exact (not_le.mpr hi (by simpa using hf)).elim
  case succ fuel ih =>
    let v := oracle (A-B) (f (steps f i))
    obtain ⟨hcount,hcut,hproj,hmax⟩ := oracle_spec (A-B) (f (steps f i))
    rw [embed_sub] at hproj hmax
    have htest : dot v.1 v.1 ≤ e^2 * dot A A ↔
        (g m n).dot (embed v.1) (embed v.1) ≤ (e:ℝ)^2 * (g m n).dot (embed A) (embed A) := by
      rw [← Rat.cast_le (K := ℝ),Rat.cast_mul,Rat.cast_pow,dot_cast,dot_cast]
    rw [loop]
    split
    · next ht =>
      refine ⟨hi,hc,?_,?_⟩
      · change topCut (f (steps f i)) _ ≤ _
        rw [hmax]
        apply (sq_le_sq₀ ((g m n).size_nn _) (mul_nonneg he.le ((g m n).size_nn _))).mp
        rw [mul_pow,Geometry.size_sq,Geometry.size_sq]
        exact htest.mp ht
      · change work m n f i + v.2 = work m n f (i+1)
        rw [work]
        exact congrArg _ hcount
    · next ht =>
      have hlt := lt_of_not_ge (mt htest.mpr ht)
      have hp := (g m n).pyth hproj
      have hnext := ih (i+1) (B+v.1) (by rw [Nat.add_right_comm]; exact hf)
        (by rw [steps,embed_add]; exact .add hc hcut) (Or.inr (by
          rw [embed_add,← sub_sub,Nat.cast_succ]
          change (g m n).dot (embed A - embed B - embed v.1)
            (embed A - embed B - embed v.1) + _ < _
          change (g m n).dot (embed A - embed B - embed v.1)
            (embed A - embed B - embed v.1) + (g m n).dot (embed v.1) (embed v.1) = _ at hp
          rcases hb with ⟨rfl,hz⟩ | hl
          · simp only [hz,sub_zero,Nat.cast_zero] at hp ⊢
            linarith
          · linarith))
      refine ⟨hnext.1,hnext.2.1,hnext.2.2.1,?_⟩
      let t := loop A e f fuel (i+1) (B+v.1)
      change work m n f i + (v.2 + t.tests) = work m n f (t.index+1)
      rw [← Nat.add_assoc,show v.2 = _ from hcount,← work]
      exact hnext.2.2.2

theorem solve_spec (A : Q m n) {e : ℚ} (he : 0 < e) (f : ℕ → ℕ) :
    Spec A e f 0 (solve A e f) := by
  refine loop_spec A (by exact_mod_cast he : 0 < (e:ℝ)) f (⌊1/e^2⌋₊ + 1) 0 0 ?_ ?_ ?_
  · rw [zero_add]
    have h : ((1/e^2 : ℚ):ℝ) ≤ ((⌊1/e^2⌋₊ + 1 : ℕ):ℝ) := by
      rw [Nat.cast_add,Nat.cast_one,← Rat.cast_natCast (α := ℝ),← Rat.cast_one (α := ℝ),← Rat.cast_add,Rat.cast_le]
      exact (Nat.lt_floor_add_one _).le
    simpa using h
  · rw [embed_zero]; exact .zero _
  · exact .inl ⟨rfl,embed_zero⟩

theorem work_mono (m n : ℕ) (f : ℕ → ℕ) : Monotone (work m n f) :=
  monotone_nat_of_le_succ fun i => by rw [work]; exact Nat.le_add_right _ _

theorem strong (A : Q m n) {e : ℚ} (he : 0 < e) (f : ℕ → ℕ) :
    let t := solve A e f
    let j := steps f t.index
    j ≤ steps f (rounds e) ∧ Cut j (embed t.sketch) ∧
    topCut (f j) (embed A - embed t.sketch) ≤ (e:ℝ) * F (embed A) ∧
    t.tests ≤ work m n f (rounds e + 1) := by
  obtain ⟨hi,hc,hr,hw⟩ := solve_spec A he f
  have hle : (solve A e f).index ≤ rounds e := Nat.le_floor hi.le
  rw [work,zero_add] at hw
  exact ⟨steps_mono f hle,hc,hr,hw.le.trans (work_mono _ _ _ (Nat.succ_le_succ hle))⟩

theorem weak (A : Q m n) {e : ℚ} (he : 0 < e) {k : ℕ} (hk : 0 < k) :
    let t := solve A e (fun _ => k)
    ((t.index*k : ℕ):ℝ) < k / (e:ℝ)^2 ∧ Cut (t.index*k) (embed t.sketch) ∧
    topCut k (embed A - embed t.sketch) ≤ (e:ℝ) * F (embed A) ∧
    t.tests = (t.index+1)*price m n k := by
  obtain ⟨hi,hc,hr,hw⟩ := solve_spec A he (fun _ => k)
  have hs (i : ℕ) : steps (fun _ => k) i = i*k := by
    induction i with
    | zero => simp [steps]
    | succ i ih => rw [steps,ih,Nat.succ_mul]
  have hp (i : ℕ) : work m n (fun _ => k) i = i*price m n k := by
    induction i with
    | zero => simp [work]
    | succ i ih => rw [work,ih,Nat.succ_mul]
  rw [hs] at hc
  rw [work,zero_add,hp] at hw
  refine ⟨?_,hc,hr,hw⟩
  rw [Nat.cast_mul]
  convert mul_lt_mul_of_pos_right hi (show (0:ℝ) < k by exact_mod_cast hk) using 1
  ring
end Sketch
