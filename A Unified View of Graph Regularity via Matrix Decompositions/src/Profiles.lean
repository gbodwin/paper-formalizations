import ThresholdChoice
open Finset
namespace GraphRegularity.OneSide
open Search
variable {n k : ℕ}

def levels (x d : Fin n → ℚ) : List (Mask n) :=
  free x d :: above x d 0 :: (List.finRange n).map fun i => above x d (x i / d i)

theorem rounded (x d : Fin n → ℚ) (hd : ∀ i, 0 ≤ d i) (t : ℚ) (ht : 0 ≤ t) :
    above x d t ∈ levels x d := by
  let F := univ.filter fun i => 0 < d i ∧ x i / d i ≤ t
  have aux (b : ℚ) (hb : b ≤ t) (h : ∀ i ∈ F, x i / d i ≤ b) :
      above x d t = above x d b := by
    funext i
    simp only [above,decide_eq_decide]
    constructor
    · exact fun h' => (mul_le_mul_of_nonneg_right hb (hd i)).trans_lt h'
    intro h'
    by_contra! hle
    rcases (hd i).eq_or_lt with hi|hi
    · rw [← hi,mul_zero] at h' hle
      exact h'.not_ge hle
    exact (lt_div_iff₀ hi |>.mpr h').not_ge
      (h i (mem_filter.mpr ⟨mem_univ _,hi,(div_le_iff₀ hi).mpr hle⟩))
  rw [levels,List.mem_cons,List.mem_cons]
  apply Or.inr
  by_cases h : F.Nonempty
  · obtain ⟨i,hi,hmax⟩ := exists_max_image F (fun j => x j / d j) h
    exact Or.inr (List.mem_map.mpr ⟨i,List.mem_finRange _,(aux _ (mem_filter.mp hi).2.2 hmax).symm⟩)
  · exact Or.inl (aux _ ht fun i hi => (h ⟨i,hi⟩).elim)

def force (l : List (Mask n)) :=
  (List.finRange n).flatMap fun i => l.map (anchor i)

theorem anchor_mem (i : Fin n) {m : Mask n} {l : List (Mask n)} (h : m ∈ l) :
    anchor i m ∈ force l :=
  List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨m,h,rfl⟩⟩

def rows (g : Fin n → Fin k) : List (Mask n) :=
  force ((masks k).map fun u i => u (g i))

-- A label may group positive multiples of an entire row together with its cost.
def Groups (A : Fin n × Fin n → ℚ) (d : Fin n → ℚ) (g : Fin n → Fin k) : Prop :=
  ∀ i j, g i = g j → ∃ c : ℚ, 0 < c ∧ d i = c * d j ∧ ∀ l, A (i,l) = c * A (j,l)

def rowx (A : Fin n × Fin n → ℚ) (t : Mask n) (i : Fin n) :=
  ∑ j, if t j then A (i,j) else 0
def colx (A : Fin n × Fin n → ℚ) (s : Mask n) (j : Fin n) :=
  ∑ i, if s i then A (i,j) else 0

theorem factors (g : Fin n → Fin k) (m : Mask n) (h : ∀ i j, g i = g j → m i = m j) :
    m ∈ (masks k).map (fun u i => u (g i)) := by
  classical
  let u := fun b => decide (∃ i, g i = b ∧ m i = true)
  refine List.mem_map.mpr ⟨u,covers _,?_⟩
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [u,decide_eq_true_eq]
  exact ⟨fun ⟨j,hj,hm⟩ => (h j i hj).symm.trans hm, fun hi => ⟨i,rfl,hi⟩⟩

theorem grouped {A : Fin n × Fin n → ℚ} {d : Fin n → ℚ} {g : Fin n → Fin k}
    (hg : Groups A d g) (t m : Mask n) (hm : m = free (rowx A t) d ∨
      ∃ b, 0 ≤ b ∧ m = above (rowx A t) d b) (a : Fin n) :
    anchor a m ∈ rows g := by
  apply anchor_mem
  apply factors
  intro i j hij
  obtain ⟨c,hc,hdi,ha⟩ := hg i j hij
  have he : rowx A t i = c * rowx A t j := by simp [rowx,ha,mul_sum,mul_ite]
  rcases hm with rfl|⟨b,_,rfl⟩
  · simp [free,hdi,he,hc.ne',mul_pos_iff_of_pos_left hc]
  · simp only [above,hdi,he,mul_left_comm b c,mul_lt_mul_iff_right₀ hc]

def candidates (A : Fin n × Fin n → ℚ) (d : Fin n → ℚ) (g : Fin n → Fin k) :=
  (rows g).flatMap fun s => (force (levels (colx A s) d)).map fun t => (s,t)

theorem count (A : Fin n × Fin n → ℚ) (d : Fin n → ℚ) (g : Fin n → Fin k) :
    (candidates A d g).length = n * 2^k * (n * (n+2)) := by
  have aux {α β : Type} (l : List α) (f : α → List β) (a : ℕ) (h : ∀ b, (f b).length = a) :
      (l.flatMap f).length = l.length * a := by
    induction l with
    | nil => simp
    | cons b l ih => simp [ih,h,add_mul,add_comm]
  have hm : ∀ m, (masks m).length = 2^m := by
    intro m
    induction m with
    | zero => simp [masks]
    | succ m ih => rw [masks,aux _ _ 2 (by simp),ih,pow_succ]
  have hf (l : List (Mask n)) : (force l).length = n * l.length := by
    rw [force,aux _ _ l.length (by simp),List.length_finRange]
  rw [candidates,aux _ _ (n * (n+2)) (by simp [hf,levels]),rows,hf,List.length_map,hm]

end GraphRegularity.OneSide
