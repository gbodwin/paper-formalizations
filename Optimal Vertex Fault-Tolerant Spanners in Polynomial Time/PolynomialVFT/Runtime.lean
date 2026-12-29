import PolynomialVFT.Profiles
noncomputable section
namespace PolynomialVFT
open SimpleGraph Finset VFTSpanners
open scoped ENNReal
attribute [local instance] Classical.propDecidable
variable {V : Type} [DecidableEq V]

variable [Fintype V] {f k U : ℕ}

theorem budget_scale (n m k f U B : ℕ) (hb : 1 ≤ B) :
    target n m k f (B*U) ≤ B*target n m k f U := by
  unfold target
  nlinarith only [Nat.mul_le_mul_left (m*f^2) hb]

theorem scaled_work {I : Type} [Fintype I] (G H : SimpleGraph V) (S : I → Finset V)
    {Z prep C : ℕ} (hs : Profile S f Z) (hm : f*Fintype.card V ≤ G.edgeFinset.card)
    (hu : f*Fintype.card V ≤ U) (hf : 1 ≤ f) (hh : H.edgeFinset.card ≤ C*U)
    (hp : prep ≤ G.edgeFinset.card*f*Z) (hc : 1 ≤ C) :
    f*work G H k prep S ≤ 16*Z*C*target (Fintype.card V) G.edgeFinset.card k f U := by
  rw [mul_assoc (16*Z)]
  exact (work_bound G H S hs hm (hu.trans (Nat.le_mul_of_pos_left _ hc)) hf hh hp).trans
    (Nat.mul_le_mul_left _ (budget_scale _ _ _ _ _ _ hc))

/-- Lemma 5.6. Charge the construction of all pairs via their bucket lists. -/
theorem lemma56 {I R : Type} [Fintype I] [Fintype R] (G : SimpleGraph V)
    (w : Sym2 V → ℝ) {D : ℕ} {h : I → V → R}
    (hw : Final G w k f D h) (hk : 1 ≤ k) (hf : 1 ≤ f) (hn : f ≤ Fintype.card V)
    (hm : f*Fintype.card V ≤ G.edgeFinset.card)
    (hu : f^(k-1)*Fintype.card V^(k+1) ≤ U^k) :
    let H := output G w (fast (bucketSets h) (2*k-1) (10*(2+2*D)))
    f*work G H k ((200*D+40)*Fintype.card I*f*Fintype.card V) (bucketSets h) ≤
      16*((200*D+40)*Fintype.card I)*(1+2*(160*D^2*(10*(2+2*D)))*20^2)*
      target (Fintype.card V) G.edgeFinset.card k f U := by
  obtain ⟨hb,hc,hr,ho⟩ := hw
  have hU := (Nat.pow_le_pow_iff_left (by omega : k ≠ 0)).mp ((scale hn hk).trans hu)
  have hh := units hk ho hu
  exact scaled_work _ _ _ (hash_profile hf hb hc hr) hm hU hf
    (hh.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))
    (by nlinarith only [Nat.mul_le_mul_right ((200*D+40)*Fintype.card I) hm, Nat.mul_le_mul_left (G.edgeFinset.card*((200*D+40)*Fintype.card I)) hf]) (by omega)

theorem average {A : Type} [Fintype A] (P Q : A → Prop) (g : A → ℕ)
    (N B : ℕ) (hp : WHP N P) (hq : WHP N Q)
    (h : ∀ x, P x → Q x → g x ≤ B) (hc : ∀ x, g x ≤ N*B) :
    ∑ x, g x ≤ Fintype.card A * (3*B) := by
  let bad := fun x => ¬P x ∨ ¬Q x
  have hb : N*count bad ≤ 2*Fintype.card A := by
    apply le_trans (Nat.mul_le_mul_left _ (count_or _ _))
    rw [mul_add,two_mul]
    exact Nat.add_le_add hp hq
  have hh (x) : g x ≤ B + (if bad x then N*B else 0) := by
    split
    · exact (hc x).trans (Nat.le_add_left _ _)
    · have ht : ¬bad x := by assumption
      simp only [bad,not_or,not_not] at ht
      exact h x ht.1 ht.2
  apply le_trans (sum_le_sum fun x _ => hh x)
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_univ,smul_eq_mul,smul_eq_mul]
  rw [count_def] at hb
  nlinarith only [Nat.mul_le_mul_right B hb]

variable [NeZero f]

def fastOutput (G : SimpleGraph V) (w : Sym2 V → ℝ) (k : ℕ) (x : Batch V f (rounds V f)) :=
  output G w (fast (sample ∘ x) (2*k-1) 32)

def randomizedWork (G : SimpleGraph V) (w : Sym2 V → ℝ) (k : ℕ)
    (x : Batch V f (rounds V f)) :=
  work G (fastOutput G w k x) k (Fintype.card V * amount f (rounds V f)) (sample ∘ x)

def sizeC := 2*2048*8192^2

theorem good_time (G : SimpleGraph V) (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e)
    (hk : 1 ≤ k) (hn : f ≤ Fintype.card V) (hm : f*Fintype.card V ≤ G.edgeFinset.card)
    (hu : f^(k-1)*Fintype.card V^(k+1) ≤ U^k)
    (x : Batch V f (rounds V f)) (hv : valid G x) (hl : loads x) :
    randomizedWork G w k x ≤ 16*98304*logs V*sizeC*
      target (Fintype.card V) G.edgeFinset.card k f U := by
  have hf := NeZero.pos f
  have hb : 0 < rounds V f := by have he := enough V f; omega
  have ho : Result G (fastOutput G w k x) w k f sizeC :=
    ⟨lemma43 G w hw k hk x hv,lemma44 G w k hk x hv hb⟩
  have hU := (Nat.pow_le_pow_iff_left (by omega : k ≠ 0)).mp ((scale hn hk).trans hu)
  have hp : Fintype.card V * amount f (rounds V f) ≤
      G.edgeFinset.card*f*(98304*f*logs V) := by
    unfold amount rounds
    nlinarith only [Nat.mul_le_mul_left (f^2*logs V) hm,
      Nat.zero_le (f^3*Fintype.card V*logs V)]
  apply Nat.le_of_mul_le_mul_left _ hf
  apply le_trans (scaled_work (k := k) G _ _ (random_profile hn hl) hm hU hf
    (units hk ho hu) hp (by decide))
  exact le_of_eq (by ring)

theorem worst_time (G : SimpleGraph V) (w : Sym2 V → ℝ) (k : ℕ)
    (hn : f ≤ Fintype.card V) (hm : f*Fintype.card V ≤ G.edgeFinset.card)
    (hu : f*Fintype.card V ≤ U) (x : Batch V f (rounds V f)) :
    randomizedWork G w k x ≤ Fintype.card V^6 * (16*98304*logs V*sizeC*
      target (Fintype.card V) G.edgeFinset.card k f U) := by
  let n := Fintype.card V
  let A := amount f (rounds V f)
  have hf := NeZero.pos f
  have hn' : 1 ≤ n := hf.trans_le hn
  have hU : 1 ≤ U := le_trans (Nat.mul_pos hf hn') hu
  have hh := (edges (fastOutput G w k x)).trans (Nat.le_mul_of_pos_right _ hU)
  have hc := crude (sample ∘ x) hf
  rw [Fintype.card_fin] at hc
  have hp : n*A ≤ G.edgeFinset.card*f*(f*A) := by
    have hl : n ≤ G.edgeFinset.card := (Nat.le_mul_of_pos_left _ hf).trans hm
    apply le_trans (Nat.mul_le_mul_right _ (hl.trans (Nat.le_mul_of_pos_right _ hf)))
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hf)
  apply Nat.le_of_mul_le_mul_left _ hf
  apply le_trans (scaled_work (k := k) G _ _ hc hm hu hf hh hp (Nat.pow_pos hn'))
  rw [← mul_assoc f (Fintype.card V^6),← mul_assoc (f*Fintype.card V^6)]
  apply Nat.mul_le_mul_right
  have ht : f^3 * n^2 ≤ n^6 := by
    apply le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn 3))
    change n^3*n^2 ≤ _
    rw [← pow_add]
    exact Nat.pow_le_pow_right hn' (by decide)
  change 16*(f*A)*n^2 ≤ f*n^6*(16*98304*logs V*sizeC)
  have ha : A = 8192*f^3*logs V := by unfold A amount rounds; ring
  rw [ha]
  unfold sizeC
  nlinarith only [Nat.mul_le_mul_left (f*logs V) ht,Nat.zero_le (f*logs V*n^6)]

/-- Lemma 4.5 in the normalized cost model. The sum includes all runs. -/
theorem lemma45 (G : SimpleGraph V) (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e)
    (hk : 1 ≤ k) (hn : f ≤ Fintype.card V) (hm : f*Fintype.card V ≤ G.edgeFinset.card)
    (hu : f^(k-1)*Fintype.card V^(k+1) ≤ U^k) :
    ∑ x : Batch V f (rounds V f), randomizedWork G w k x ≤
      Fintype.card (Batch V f (rounds V f)) * (3*(16*98304*logs V*sizeC*
        target (Fintype.card V) G.edgeFinset.card k f U)) := by
  have hU := (Nat.pow_le_pow_iff_left (by omega : k ≠ 0)).mp ((scale hn hk).trans hu)
  exact average _ _ _ _ _ (valid_tail G hn) (loads_whp f) (good_time G w hw hk hn hm hu)
    (worst_time G w k hn hm hU)

theorem fast_whp (G : SimpleGraph V) (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e)
    (hk : 1 ≤ k) (hn : f ≤ Fintype.card V) :
    WHP (Fintype.card V) (fun x : Batch V f (rounds V f) =>
      Result G (fastOutput G w k x) w k f sizeC) := by
  refine le_trans (Nat.mul_le_mul (Nat.le_self_pow (by decide : 6 ≠ 0) _)
    (count_mono ?_)) (valid_tail G hn)
  intro x hx hv
  have he := enough V f
  exact hx ⟨lemma43 G w hw k hk x hv,lemma44 G w k hk x hv (by omega)⟩
end PolynomialVFT
