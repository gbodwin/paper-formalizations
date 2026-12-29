import GraphRegularity.Consequences

noncomputable section
open scoped Classical RealInnerProductSpace
open Finset
namespace GraphRegularity.Geometric

def dims (n : ℕ) (_ : Unit) := n
abbrev I (n : ℕ) := Index (dims n)
def ix (n : ℕ) : I n ≃ Fin n := Equiv.piUnique (fun _ : Unit => Fin n)
def w (i : ℕ) : ℝ := (1/8:ℝ)^i
def tensor (n : ℕ) : Vec (I n) := WithLp.toLp 2 fun p => w (ix n p).val
variable {n : ℕ}
def tailV (n i : ℕ) : Vec (I n) := WithLp.toLp 2 fun p =>
  if i ≤ (ix n p).val then w (ix n p).val else 0
def unitAt (p : I n) : Box (dims n) := fun j k => decide (k = p j)

theorem pos (i : ℕ) : 0 < w i := by unfold w; positivity

theorem tail_nn (i : ℕ) (p : I n) : 0 ≤ tailV n i p := by
  change 0 ≤ if i ≤ (ix n p).val then w (ix n p).val else 0
  split
  · exact (pos _).le
  · exact le_rfl

theorem tail_sum {i : ℕ} (hi : i ≤ n) :
    ∑ p, tailV n i p ≤ 8/7*w i := by
  let f : ℕ → ℝ := fun j => if i ≤ j then w j else 0
  change ∑ p, f (ix n p).val ≤ _
  rw [(ix n).sum_comp (fun k => f k.val),Fin.sum_univ_eq_sum_range f n,
    ← sum_range_add_sum_Ico f hi]
  have z : ∑ k ∈ range i, f k = 0 := sum_eq_zero fun k hk =>
    ite_eq_right (not_le.mpr (mem_range.mp hk))
  let g (j : ℕ) := -(8/7) * w j
  rw [z,zero_add]
  calc
    _ = ∑ k ∈ Ico i n, (g (k+1) - g k) := by
      apply sum_congr rfl
      intro k hk
      rw [show f k = w k from ite_eq_left (mem_Ico.mp hk).1]
      unfold g w
      rw [pow_succ]
      ring
    _ ≤ _ := by
      rw [sum_Ico_sub g hi]
      unfold g
      linarith only [pos n]

theorem entry (p q : I n) : boxAtom (unitAt p) q = if q = p then 1 else 0 := by
  simp [boxAtom,unitAt,funext_iff]

theorem extract (y : Vec (I n)) (p : I n) : ⟪y,boxAtom (unitAt p)⟫ = y p := by
  simp [PiLp.inner_apply,entry]

theorem unit_norm (p : I n) : ‖boxAtom (unitAt p)‖ = 1 := by
  have h := extract (boxAtom (unitAt p)) p
  rw [real_inner_self_eq_norm_sq,entry,ite_eq_left rfl] at h
  nlinarith [norm_nonneg (boxAtom (unitAt p))]

theorem unique {i : ℕ} (hi : i < n) (C : Box (dims n))
    (h : w i ≤ score (tailV n i) (boxAtom C)) :
    boxAtom C = boxAtom (unitAt ((ix n).symm ⟨i,hi⟩)) := by
  let S : Finset (I n) := univ.filter (fun p => ∀ j, C j (p j))
  have inner : ⟪tailV n i,boxAtom C⟫ = ∑ p ∈ S, tailV n i p := by
    simp [S,sum_filter,PiLp.inner_apply,boxAtom]
  have card : ‖boxAtom C‖^2 = (S.card:ℝ) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [boxAtom,S,ite_pow]
  have hn : 0 < ‖boxAtom C‖ := by
    by_contra! e
    have z := le_antisymm e (norm_nonneg _)
    rw [score,z,div_zero] at h
    exact (pos i).not_ge h
  rw [score,inner,abs_of_nonneg (sum_nonneg fun p _ => tail_nn i p),le_div_iff₀ hn] at h
  have lim := h.trans ((sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun p _ _ => tail_nn i p)).trans (tail_sum hi.le))
  have c : S.card = 1 := by
    have u : ‖boxAtom C‖ ≤ 8/7 :=
      le_of_mul_le_mul_left (by linarith only [lim]) (pos i)
    have l : (0:ℝ) < S.card := card ▸ pow_pos hn 2
    have b : (S.card:ℝ) < 2 := by nlinarith only [card,pow_le_pow_left₀ hn.le u 2]
    have h1 : 0 < S.card := by exact_mod_cast l
    have h2 : S.card < 2 := by exact_mod_cast b
    omega
  obtain ⟨p,hp⟩ := card_eq_one.mp c
  have h1 : ‖boxAtom C‖ = 1 := by rw [c] at card; push_cast at card; nlinarith only [card,hn]
  rw [hp,sum_singleton,h1,mul_one] at h
  have eq : (ix n p).val = i := by
    change w i ≤ if i ≤ (ix n p).val then w (ix n p).val else 0 at h
    split at h
    next le =>
      by_contra he
      have e := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/8)
        (by norm_num) (show i+1 ≤ (ix n p).val by omega)
      rw [pow_succ] at e
      unfold w at h
      have e' := pos i
      unfold w at e'
      linarith
    next => exact ((pos _).not_ge h).elim
  rw [show (ix n).symm ⟨i,hi⟩ = p from (ix n).symm_apply_eq.mpr (Fin.ext eq.symm)]
  apply PiLp.ext
  intro j
  have hh : (∀ b, C b (j b)) ↔ j = p := by
    simpa [S] using (show j ∈ S ↔ j = p by rw [hp,mem_singleton])
  rw [entry]
  simp [boxAtom,hh]

def Matches (n i : ℕ) := ∀ j : Fin n, j.val < i →
  boxAtom (pick (tensor n) boxAtom j.val) = boxAtom (unitAt ((ix n).symm j))

theorem remainder {i : ℕ} (h : Matches n i) :
    tensor n - approx (tensor n) boxAtom i = tailV n i := by
  apply PiLp.ext
  intro p
  by_cases hp : (ix n p).val < i
  · have m := nested (tensor n) boxAtom (show (ix n p).val + 1 ≤ i from hp)
      (selected_mem _ _ _)
    rw [h _ hp,Equiv.symm_apply_apply] at m
    have z : ⟪tensor n - approx (tensor n) boxAtom i,boxAtom (unitAt p)⟫ = 0 :=
      Submodule.starProjection_inner_eq_zero _ _ m
    rw [extract] at z
    rw [z]
    simp [tailV,not_le.mpr hp]
  · obtain ⟨c,hc⟩ := expansion (tensor n) boxAtom i
    rw [← hc]
    let ev := PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : I n => ℝ) p
    change ev (tensor n - ∑ k : Fin i, c k • boxAtom (pick (tensor n) boxAtom k.val)) = _
    rw [map_sub,map_sum]
    have e (j : Fin i) : ev (c j • boxAtom (pick (tensor n) boxAtom j.val)) = 0 := by
      let k : Fin n := ⟨j.val,by have := (ix n p).isLt; omega⟩
      have neq : p ≠ (ix n).symm k := by
        intro eq
        have he : (ix n p).val = j.val := congrArg Fin.val ((ix n).eq_symm_apply.mp eq)
        omega
      rw [h k j.isLt]
      simp [ev,entry,neq]
    rw [sum_eq_zero (fun j _ => e j),sub_zero]
    simp [tensor,ev,tailV,le_of_not_gt hp]

theorem hits (n i : ℕ) : Matches n i := by
  induction i with
  | zero => intro j hj; omega
  | succ i ih =>
    intro j hj
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with l|l
    · exact ih j l
    subst i
    apply unique j.isLt
    let C := unitAt ((ix n).symm j)
    have e : score (tailV n j.val) (boxAtom C) = w j.val := by
      rw [score,extract,unit_norm,div_one]
      simp [tailV,abs_of_pos (pos j.val)]
    rw [← e,← remainder ih]
    exact (univ.exists_max_image
      (fun D => score (tensor n - approx (tensor n) boxAtom j.val) (boxAtom D))
      univ_nonempty).choose_spec.2 C (mem_univ _)

theorem no_relative_step (n : ℕ) (i : ℕ) (hi : i < n) :
    ‖tensor n - approx (tensor n) boxAtom (i+1)‖ < phi (tensor n) boxAtom i := by
  let p : I n := (ix n).symm ⟨i,hi⟩
  have l := residual (tensor n) boxAtom i (unitAt p)
  rw [remainder (hits n i),extract,unit_norm,mul_one] at l
  have e : tailV n i p = w i := by simp [tailV,p]
  rw [e,abs_of_pos (pos i)] at l
  rw [remainder (hits n (i+1))]
  have u : ‖tailV n (i+1)‖ ≤ ∑ j, tailV n (i+1) j := by
    apply le_of_sq_le_sq _ (show 0 ≤ ∑ j, tailV n (i+1) j from sum_nonneg fun j _ => tail_nn (i+1) j)
    rw [EuclideanSpace.real_norm_sq_eq]
    exact sum_sq_le_sq_sum_of_nonneg (fun j _ => tail_nn (i+1) j)
  have e' : w (i+1) = w i / 8 := by unfold w; rw [pow_succ]; ring
  exact (u.trans (tail_sum hi)).trans_lt (by linarith only [pos i,l,e'])

end GraphRegularity.Geometric
