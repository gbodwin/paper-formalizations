import MLWAS.LasVegas
open MLWAS Finset
open scoped Classical
noncomputable section
namespace Coin
variable {V : Type} [Fintype V] {G : Graph V} {H : Edges V} {x y : V}
  {A R : Finset V} {P : Finset (V × V)} {r b : ℕ}

def sample (R : Finset V) (w : V → V) := univ.filter fun v => w v ∈ R
def space (V : Type) [Fintype V] := Fintype.card V ^ Fintype.card V

theorem count (A R : Finset V) :
    (univ.filter (fun w : V → V => ∀ i ∈ A, w i ∈ R)).card ≤
      R.card^A.card * Fintype.card V^(Fintype.card V-A.card) := by
  let event := univ.filter (fun w : V → V => ∀ i ∈ A, w i ∈ R)
  let T := fun i => if i ∈ A then R else univ
  let embed : ↥event → ∀ i, ↥(T i) := fun w i => ⟨w.val i,by
    unfold T
    split
    next h => exact (mem_filter.mp w.property).2 _ h
    exact mem_univ _⟩
  have inj : Function.Injective embed := by
    intro w u h
    exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))
  have k := Fintype.card_le_of_injective embed inj
  rw [Fintype.card_coe,Fintype.card_pi] at k
  apply k.trans
  simp only [Fintype.card_coe,T,apply_ite Finset.card,card_univ]
  rw [prod_ite,prod_const,prod_const]
  have eq : (univ.filter fun i => i ∉ A) = Aᶜ := by ext; simp
  simp [eq,card_compl]

theorem total (R : Finset V) : ∑ w : V → V, (sample R w).card ≤ R.card*space V := by
  by_cases nz : Fintype.card V = 0
  · have : R.card = 0 := Nat.eq_zero_of_le_zero ((card_le_univ R).trans nz.le)
    apply le_trans (sum_le_card_nsmul _ _ 0 (fun w _ =>
      (card_le_univ (sample R w)).trans nz.le))
    simp
  unfold sample
  simp_rw [card_filter]
  rw [sum_comm]
  apply le_trans (sum_le_card_nsmul _ _ (R.card*Fintype.card V^(Fintype.card V-1)) ?_)
  · rw [card_univ,smul_eq_mul,mul_left_comm]
    unfold space
    conv_rhs => rhs; rhs; rw [← Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero nz)]
    rw [pow_succ,mul_comm (Fintype.card V)]
    exact le_rfl
  · intro v _
    simpa using count {v} R

def avoid (A R : Finset V) := univ.filter fun w : V → V => Disjoint (sample R w) A

theorem few (a : 0 < A.card) (p : R.card = Fintype.card V ∨
    128*Fintype.card V ≤ R.card*A.card) :
    128*(avoid A R).card ≤ space V := by
  have s : avoid A R ⊆ (univ.filter (fun w : V → V => ∀ i ∈ A, w i ∈ Rᶜ)) := by
    intro w hw
    exact mem_filter.mpr ⟨mem_univ _,fun i hi => mem_compl.mpr fun hm =>
      disjoint_left.mp (mem_filter.mp hw).2 (mem_filter.mpr ⟨mem_univ _,hm⟩) hi⟩
  apply (Nat.mul_le_mul_left 128 ((card_le_card s).trans (count A Rᶜ))).trans
  rw [card_compl,← Nat.mul_assoc]
  have h := card_le_univ R
  have aux : 128*(Fintype.card V-R.card)^A.card ≤ Fintype.card V^A.card := by
    by_cases eq : R.card = Fintype.card V
    · simp [eq,zero_pow a.ne']
    have bound := p.resolve_left eq
    rw [Nat.mul_comm R.card] at bound
    have u := Repair.bernoulli (Fintype.card V-R.card) R.card A.card
    rw [Nat.sub_add_cancel h] at u
    apply Nat.le_of_mul_le_mul_left _ (show 0 < Fintype.card V-R.card by omega)
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right _ (by omega)).trans u
  apply le_trans (Nat.mul_le_mul_right _ aux)
  rw [← pow_add,Nat.add_sub_of_le (card_le_univ _)]
  exact le_rfl


def large (r : ℕ) (A : Finset V) := 0 < A.card ∧ Fintype.card V ≤ r*A.card

def Ready (G : Graph V) (H : Edges V) (r : ℕ) (x y : V) :=
  (∀ T, SampleHit G H T x y) ∨
    ∃ A B : Finset V, large r A ∧ large r B ∧
      ∀ T, ¬Disjoint T A → ¬Disjoint T B → SampleHit G H T x y

def remainder (G : Graph V) (H : Edges V) (P : Finset (V × V)) (T : Finset V) :=
  P.filter fun e => ¬ SampleHit G H T e.1 e.2

def DrawRate (R : Finset V) (r : ℕ) := R.card = min (Fintype.card V) (128*r)

theorem fail_pair (rate : DrawRate R r) (a : Ready G H r x y) :
    64*(univ.filter fun w : V → V => ¬ SampleHit G H (sample R w) x y).card ≤ space V := by
  rcases a with h|⟨A,B,h,k,use⟩
  · simp [h]
  have sub : (univ.filter fun w : V → V => ¬ SampleHit G H (sample R w) x y)
      ⊆ avoid A R ∪ avoid B R := by
    intro w hw
    by_cases m : Disjoint (sample R w) A
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,m⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,
      by_contra fun n => (mem_filter.mp hw).2 (use _ m n)⟩)
  have l : ∀ C : Finset V, large r C → 128*(avoid C R).card ≤ space V := by
    intro C hc
    apply few hc.1
    unfold DrawRate at rate
    rw [rate]
    rcases le_total (Fintype.card V) (128*r) with e|e
    · exact Or.inl (min_eq_left e)
    right
    rw [min_eq_right e,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hc.2
  have := (card_le_card sub).trans (card_union_le ..)
  have := l A h
  have := l B k
  omega

theorem total_rem (rate : DrawRate R r) (ok : ∀ e ∈ P, Ready G H r e.1 e.2) :
    64*(∑ w : V → V, (remainder G H P (sample R w)).card) ≤ P.card * space V := by
  unfold remainder
  simp_rw [card_filter]
  rw [sum_comm,mul_sum,← smul_eq_mul]
  apply sum_le_card_nsmul
  intro e he
  rw [← card_filter]; exact fail_pair rate (ok e he)

theorem tail (f : (V → V) → ℕ) (d : ℕ) (hd : 0 < d)
    (l : 4 * (∑ w, f w) ≤ d * space V) :
    4*(univ.filter fun w => d < f w).card ≤ space V := by
  let U := univ.filter fun w => d < f w
  have a : U.card*d ≤ ∑ w, f w := by
    rw [← smul_eq_mul]
    apply le_trans (card_nsmul_le_sum U f d fun i hi => (mem_filter.mp hi).2.le)
    exact sum_le_sum_of_subset (subset_univ _)
  apply Nat.le_of_mul_le_mul_left _ hd
  rw [show d*(4*U.card) = 4*(U.card*d) by ring]
  exact (Nat.mul_le_mul_left 4 a).trans l

def Bad (G : Graph V) (H : Edges V) (P : Finset (V × V)) (R : Finset V) :=
  (univ.filter fun w : V → V => P.card < 16*(remainder G H P (sample R w)).card) ∪
    (univ.filter fun w : V → V => 4*R.card < (sample R w).card)

theorem good_count (rate : DrawRate R r) (hp : P.Nonempty) (hr : 0 < r)
    (ok : ∀ e ∈ P, Ready G H r e.1 e.2) : 2*(Bad G H P R).card ≤ space V := by
  obtain ⟨e,he⟩ := hp
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨e.1⟩
  have hR : 0 < R.card := by rw [show R.card = _ from rate]; exact lt_min hn (by positivity)
  have a := tail (fun w => 16*(remainder G H P (sample R w)).card) _ (card_pos.mpr ⟨e,he⟩)
    (by rw [← mul_sum,← Nat.mul_assoc]; exact total_rem rate ok)
  have b := tail (fun w => (sample R w).card) (4*R.card) (by positivity)
    (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (total _))
  unfold Bad
  apply le_trans (Nat.mul_le_mul_left 2 (card_union_le ..))
  omega


theorem find_sample (rate : DrawRate R r) (hp : P.Nonempty) (hr : 0 < r)
    (ok : ∀ e ∈ P, Ready G H r e.1 e.2) :
    ∃ w, 16*(remainder G H P (sample R w)).card ≤ P.card ∧ (sample R w).card ≤ 4*R.card := by
  have low := good_count rate hp hr ok
  by_contra! h
  have all : (univ : Finset (V → V)) ⊆ Bad G H P R := by
    intro w _
    by_cases c : 16*(remainder G H P (sample R w)).card ≤ P.card
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h w c⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,lt_of_not_ge c⟩)
  have a := card_le_card all
  rw [card_univ,Fintype.card_fun] at a
  have pos : 0 < Fintype.card (V → V) := Fintype.card_pos_iff.mpr ⟨id⟩
  rw [Fintype.card_fun] at pos
  unfold space at low
  omega

def Premise (G : Graph V) (D : ℝ) :=
  ∀ P : Finset (V × V), P.Nonempty →
    ∃ H : Edges V, H ⊆ G.E ∧ (H.card:ℝ) ≤ D*Fintype.card V*root4 P.card ∧
      ∃ r : ℕ, 0 < r ∧ 512*(r:ℝ) ≤ D^2 * Real.sqrt P.card ∧
      ∀ e ∈ P, Ready G H r e.1 e.2

theorem prepare {D : ℝ} (hd : 0 ≤ D) (pre : Premise G D) :
    AhmedEtAlPreparation G D := by
  intro P hp
  obtain ⟨H,sub,c,r,hr,bd,ok⟩ := pre P hp
  obtain ⟨R,_,card⟩ := exists_subset_card_eq (s := (univ : Finset V))
    (show min (Fintype.card V) (128*r) ≤ _ by rw [card_univ]; exact min_le_left ..)
  obtain ⟨w,shrink,size⟩ := find_sample (R := R) card hp hr ok
  refine ⟨_,H,sample R w,sub,filter_subset ..,shrink,?_,c,?_⟩
  · exact fun e he h => by_contra fun n => h (mem_filter.mpr ⟨he,n⟩)
  · unfold root4
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    apply le_trans _ bd
    exact_mod_cast size.trans (by rw [card]; have := min_le_right (Fintype.card V) (128*r); omega :
      4*R.card ≤ 512*r)

theorem sampled_pairwise {D : ℝ} (hd : 0 ≤ D) (pre : Premise G D) (hw : 1 ≤ G.W)
    (P : Finset (V × V)) :
    ∃ F, Rounds G D P F ∧ F ⊆ G.E ∧ (∀ e ∈ P, Covers G F (6*G.W) e.1 e.2) ∧
      (F.card:ℝ) ≤ 50*D*Fintype.card V*G.W*root4 P.card := by
  obtain ⟨F,r⟩ := build_rounds (prepare hd pre) P
  exact ⟨F,r,rounds_spec hd hw r⟩

end Coin
end
