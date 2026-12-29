import WeightedAdditive.Moments
open Finset
open scoped Classical
noncomputable section
namespace WA
variable {V : Type} {G : Graph V} {F H A B : Ed V} {Z Y : Finset V}
  {x y z : V} {a b c : ℝ} {i j d : ℕ}

variable {α : Type} {μ : Law α} {O : α → Ed V} {P : Finset (V × V)} {B₀ : ℕ}

/-- Explicit randomized output, with its size accounted for before discarding oversized draws. -/
structure Trial (μ : Law α) (O : α → Ed V) (G : Graph V) (P : Finset (V × V))
    (B₀ : ℕ) (c : ℝ) : Prop where
  sub : ∀ z, O z ⊆ G.E
  size : μ.avg (fun z => (#(O z) : ℝ)) ≤ B₀
  success : ∀ p ∈ P, 1/49 ≤ μ.prob (fun z => OK G (O z) c p)

def cap (O : α → Ed V) (b : ℕ) (z : α) := if #(O z) ≤ 98*b then O z else ∅

theorem Trial.capped (h : Trial μ O G P B₀ c) (hb : 0 < B₀) (p : V × V) (hp : p ∈ P) :
    μ.prob (fun z => ¬OK G (cap O B₀ z) c p) ≤ 97/98 := by
  let big := fun z => 98*B₀ < #(O z)
  have m : (98 * (B₀:ℝ)) * μ.prob big ≤ B₀ := by
    unfold Law.prob
    rw [← μ.mul]
    apply le_trans _ h.size
    apply μ.mono
    intro z
    by_cases hz : big z
    · rw [ind_yes hz,mul_one]
      exact_mod_cast (show 98*B₀ ≤ #(O z) from Nat.le_of_lt hz)
    rw [ind_no hz,mul_zero]
    positivity
  have t : μ.prob big ≤ 1/98 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (98:ℝ)*B₀)
    linarith
  have s : μ.prob (fun z => OK G (O z) c p) ≤
      μ.prob (fun z => OK G (cap O B₀ z) c p) + μ.prob big := by
    unfold Law.prob
    rw [← μ.add]
    apply μ.mono
    intro z
    by_cases hz : big z
    · rw [ind_yes hz]
      exact (ind_le _).trans (le_add_of_nonneg_left (ind_nn _))
    have le : #(O z) ≤ 98*B₀ := le_of_not_gt hz
    simp [cap,le,ind_no hz]
  linarith [h.success p hp,μ.complement (fun z => OK G (cap O B₀ z) c p)]

def Draw (α : Type) : ℕ → Type
  | 0 => Unit
  | k+1 => α × Draw α k

def draws (μ : Law α) : (k : ℕ) → Law (Draw α k)
  | 0 => ⟨{()},fun _ => 1,by simp,by change (∑ _ ∈ ({()} : Finset Unit), (1:ℝ)) = 1; simp⟩
  | k+1 => μ.independent (draws μ k)

def run (O : α → Ed V) (b : ℕ) : (k : ℕ) → Draw α k → Ed V
  | 0, _ => ∅
  | k+1, (x,xs) => cap O b x ∪ run O b k xs

theorem Trial.run_bound (h : Trial μ O G P B₀ c) (k : ℕ) (xs : Draw α k) :
    run O B₀ k xs ⊆ G.E ∧ #(run O B₀ k xs) ≤ k*(98*B₀) := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    obtain ⟨x,xs⟩ := xs
    obtain ⟨sub,sz⟩ := ih xs
    have e : cap O B₀ x ⊆ G.E ∧ #(cap O B₀ x) ≤ 98*B₀ := by
      unfold cap
      split
      · exact ⟨h.sub x,by assumption⟩
      simp
    rw [run,Nat.succ_mul,add_comm (k*_)]
    exact ⟨union_subset e.1 sub,(card_union_le ..).trans (Nat.add_le_add e.2 sz)⟩

theorem Trial.failure (h : Trial μ O G P B₀ c) (hb : 0 < B₀)
    (p : V × V) (hp : p ∈ P) (k : ℕ) :
    (draws μ k).prob (fun z => ¬OK G (run O B₀ k z) c p) ≤ (97/98)^k := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact ((draws μ 0).mono (fun _ => ind_le _)).trans (le_of_eq ((draws μ 0).const _))
  | succ k ih =>
    let f := fun x => ¬OK G (cap O B₀ x) c p
    let g := fun xs => ¬OK G (run O B₀ k xs) c p
    rw [draws,pow_succ']
    apply le_trans _ ((μ.joint (draws μ k) f g).le.trans
      (mul_le_mul (h.capped hb p hp) ih ((draws μ k).nnProb g) (by positivity)))
    apply Law.prob_mono
    rintro ⟨x,xs⟩ bad
    rw [run] at bad
    exact ⟨fun hx => bad (OK.mono hx subset_union_left le_rfl),
      fun hxs => bad (OK.mono hxs subset_union_right le_rfl)⟩

def leftOver (G : Graph V) (P : Finset (V × V)) (H : Ed V) (c : ℝ) :=
  P.filter fun p => ¬ OK G H c p

theorem Trial.left (h : Trial μ O G P B₀ c) (hb : 0 < B₀) (k : ℕ) :
    (draws μ k).avg (fun z => (#(leftOver G P (run O B₀ k z) c) : ℝ)) ≤
      #P * (97/98:ℝ)^k := by
  let f := fun p z => ind (¬OK G (run O B₀ k z) c p)
  have eq : ∀ z, (#(leftOver G P (run O B₀ k z) c) : ℝ) = ∑ p ∈ P, f p z :=
    fun _ => ind_card _ _
  rw [funext eq,(draws μ k).summation P f]
  exact (sum_le_sum (fun p hp => h.failure hb p hp k)).trans (by simp)

theorem decay (k : ℕ) : (97/98:ℝ)^(98*k) ≤ (1/2:ℝ)^k := by
  have h := power_tail ⟨1/98,by norm_num,by norm_num⟩ 98
  change (1-1/98:ℝ)^98 * (1+(98:ℝ)* (1/98)) ≤ 1 at h
  rw [pow_mul]
  apply pow_le_pow_left₀ (by positivity) _ _
  rw [show (1-1/98:ℝ) = 97/98 by norm_num] at h
  linarith

theorem Trial.toRound (h : Trial μ O G P B₀ c) (hb : 0 < B₀) :
    Round G P (67228*B₀) c := by
  let k := 98*7
  obtain ⟨z,_,_,le⟩ := (draws μ k).small
    (fun z => (#(leftOver G P (run O B₀ k z) c) : ℝ))
  obtain ⟨sub,sz⟩ := h.run_bound k z
  refine ⟨_,sub,sz.trans (by unfold k; apply le_of_eq; ring),
    leftOver G P (run O B₀ k z) c,?_,?_⟩
  · have l := (le.trans (h.left hb k)).trans
      (mul_le_mul_of_nonneg_left (decay 7) (Nat.cast_nonneg _))
    have w : (128:ℝ)*#(leftOver G P (run O B₀ k z) c) ≤ #P := by linarith
    exact_mod_cast w
  intro p hp hn
  exact Classical.byContradiction fun he => hn (mem_filter.mpr ⟨hp,he⟩)

theorem Trial.highProbability (h : Trial μ O G P B₀ c) (hb : 0 < B₀) (k : ℕ) :
    (draws μ (98*k)).prob (fun z => ¬ Spans G (run O B₀ (98*k) z) P c) ≤
      #P * (1/2:ℝ)^k := by
  apply le_trans _ ((h.left hb (98*k)).trans
    (mul_le_mul_of_nonneg_left (decay k) (Nat.cast_nonneg _)))
  apply Law.mono
  intro z
  by_cases hs : Spans G (run O B₀ (98*k) z) P c
  · rw [ind_no (not_not.mpr hs)]; positivity
  rw [ind_yes hs]
  have e : 0 < #(leftOver G P (run O B₀ (98*k) z) c) := by
    by_contra hn
    apply hs
    refine ⟨(h.run_bound _ z).1,fun p hp => ?_⟩
    apply show OK G (run O B₀ (98*k) z) c p → _ from id
    by_contra no
    exact hn (card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,no⟩⟩)
  exact_mod_cast (show 1 ≤ _ from e)

end WA
