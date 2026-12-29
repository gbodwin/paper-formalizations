import LocalError.LightDrive
namespace LocalError.Lamp
open SimpleGraph Finset Network Finish Ordered
variable {V : Type} [DecidableEq V] [Fintype V] {N : Network V} [DecidableRel N.G.Adj]
  {T : Edges V} {g : ℝ} {vs : List V} {w : Sym2 V → ℚ}

def prepare (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) (w : Sym2 V → ℚ)
    (T : Edges V) (d : ℕ) : Edges V × ℕ :=
  let B := start G vs w d vs
  let cap := (d:ℚ) * ∑ e ∈ T, w e
  (T ∪ B.1.filter (fun e => (Fintype.card V:ℚ)*w e ≤ cap),B.2)

theorem prepare_spec (hvs : ∀ v, v ∈ vs) (hd : vs.Nodup) (hwt : ∀ e, (w e : ℝ) = N.w e)
    (ht : N.Connected T) (hv : N.Valid T) (hg : 0 ≤ g) (eq : (Fintype.card V:ℝ)*g = N.weight T)
    (hn : 0 < (Fintype.card V:ℝ)) (d : ℕ) :
    let a := prepare N.G vs w T d
    let H := a.1
    N.Valid H ∧ T ⊆ H ∧ N.weight H ≤ (1+((d^2:ℕ):ℝ))*N.weight T ∧
      N.Rich H (N.mass T g) (N.weight T) (d*g) 1 := by
  obtain ⟨hB,hc,hb⟩ := seed_spec hvs hwt d
  let B := seed N.G vs w d
  let E := B.filter (fun e => N.w e ≤ d*g)
  let H := T ∪ E
  have same : (prepare N.G vs w T d).1 = H := by
    simp only [prepare,(start_meter N.G hvs hd w d).1]
    unfold H E B
    congr 1
    apply filter_congr
    intro e _
    have he : ((∑ e ∈ T, w e : ℚ):ℝ) = N.weight T := by
      clear ht hv eq
      unfold Network.weight
      induction T using Finset.induction_on with
      | empty => simp
      | @insert k S h ih => rw [sum_insert h,sum_insert h,Rat.cast_add,hwt,ih]
    rw [← Rat.cast_le (K := ℝ),Rat.cast_mul,Rat.cast_natCast,hwt,
      Rat.cast_mul,Rat.cast_natCast,he,← eq,mul_left_comm,mul_le_mul_iff_right₀ hn]
  dsimp only
  rw [same]
  have hE : N.Valid E := fun e he => hB e (mem_filter.mp he).1
  refine ⟨hv.union hE,subset_union_left,?_,?_⟩
  · apply (N.weight_union _ _).trans
    calc
      _ ≤ N.weight T + ∑ _e ∈ E, (d:ℝ)*g :=
        add_le_add le_rfl (sum_le_sum (fun _ h => (mem_filter.mp h).2))
      _ = N.weight T + (E.card : ℝ)*(d*g) := by simp
      _ ≤ N.weight T + Fintype.card V*d*(d*g) := add_le_add le_rfl
        (mul_le_mul_of_nonneg_right
          (by exact_mod_cast (card_filter_le B (fun e => N.w e ≤ d*g)).trans hc) (by positivity))
      _ = _ := by rw [← eq,Nat.cast_pow];ring
  intro u v a e W hw hM
  rw [one_mul]
  by_cases h : (d:ℝ)*g ≤ W
  · refine ⟨N.ball T u W,h.trans (ball_mass ht hg hM u),?_⟩
    exact fun _ hx => (mem_ball.mp hx).mono subset_union_left
  have hn : s(u,v) ∉ B := fun h' => e (mem_union_right _ (mem_filter.mpr
    ⟨h',hw.trans (le_of_not_ge h)⟩))
  obtain ⟨A,hA,ha⟩ := hb u v a hn
  refine ⟨A,?_,?_⟩
  · calc
      _ ≤ (A.card : ℝ)*g := mul_le_mul_of_nonneg_right (by exact_mod_cast hA) hg
      _ = ∑ _x ∈ A, g := by simp
      _ ≤ _ := sum_le_sum (fun _ _ => N.mass_ge T g _)
  intro x hx
  obtain ⟨ax,ex,wx⟩ := ha x hx
  have w := wx.trans hw
  exact (step ax (mem_union_right _ (mem_filter.mpr ⟨ex,w.trans (le_of_not_ge h)⟩))).weaken w

end LocalError.Lamp
