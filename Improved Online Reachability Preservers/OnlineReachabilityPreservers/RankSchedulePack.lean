import OnlineReachabilityPreservers.WindowPairOffset

/-! Group any finite number of scores at once. The largest score controls
the capacity. Each smaller one has a fixed offset at its own coarser width. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.RankSchedule
open WindowPair Finset
variable {p q L N e h : ℕ} {s u : Finset (Fin p)} {a : Fin q → Fin p → ℕ} {b : Fin p → ℕ}

/-- Keep one fifth per positive offset. No retained position lies in
any of those shifted cells, including cells of other retained labels. -/
theorem avoid (order : ∀ j, Ordered s (a j) b)
    (g k : Fin q → ℕ)
    (diff : ∀ j, ∀ i ∈ u, b i/L/g j = a j i/L/g j + k j)
    (J : Finset (Fin q)) :
    ∃ v ⊆ u, u.card ≤ 5^J.card * v.card ∧
      ∀ j ∈ J, k j ≠ 0 → ∀ i ∈ v, ∀ y ∈ v, rank s i/L/g j ≠ a j y/L/g j := by
  induction J using Finset.induction_on with
  | empty => exact ⟨u,Subset.rfl,by simp,by simp⟩
  | @insert j J off ih =>
    obtain ⟨v,sub,first,apart⟩ := ih
    let cell (x : ℕ) (le : x ≤ s.card) : Fin (s.card+1) :=
      ⟨x/L/g j, Nat.lt_succ_of_le ((Nat.div_le_self ..).trans ((Nat.div_le_self ..).trans le))⟩
    let here (i) := cell (rank s i) (rank_le ..)
    let lo (i) := cell (a j i) (((order j i).1.trans (order j i).2).trans (rank_le ..))
    obtain ⟨w,inside,next,choice⟩ := exists_fifth_equal_or_cut v here lo
    refine ⟨w,inside.trans sub,first.trans ?_,?_⟩
    · rw [card_insert_of_notMem off,pow_succ,mul_assoc]
      exact Nat.mul_le_mul_left _ next
    intro r hr nz i hi y hy
    rcases mem_insert.mp hr with rfl|m
    · rcases choice with same|cut
      · have bound : b i/L/g r ≤ rank s i/L/g r := Nat.div_le_div_right (Nat.div_le_div_right (order r i).2)
        have eq : rank s i/L/g r = a r i/L/g r := congrArg Fin.val (same i hi)
        have := diff r i (sub (inside hi))
        omega
      exact fun eq => cut i hi y hy (Fin.ext eq)
    exact apart r m nz i (inside hi) y (inside hy)

def Pack (s : Finset (Fin p)) (a : Fin q → Fin p → ℕ) (b : Fin p → ℕ)
    (L m : ℕ) : Prop :=
  ∃ n, n*L ≤ 2*s.card + L ∧ ∃ v ⊆ s, m ≤ 5^(q+1)*v.card ∧ ∃ tag : Fin p → ℕ,
    (∀ i ∈ v, tag i < n) ∧ (∀ j, (v.filter fun i => tag i = j).card ≤ L) ∧
    Separate s v tag b ∧ ∀ j, Separate s v tag (a j)

theorem pack (part : u ⊆ s) (order : ∀ j, Ordered s (a j) b)
    (top : ∀ i, b i ≤ rank s i) (pos : 0 < L)
    (g k : Fin q → ℕ)
    (diff : ∀ j, ∀ i ∈ u, b i/L/g j = a j i/L/g j + k j)
    (unit : ∀ j, k j = 0 → g j = 1) :
    Pack s a b L u.card := by
  obtain ⟨v,sub,credit,away⟩ := avoid (u:=u) order g k diff univ
  rw [card_univ,Fintype.card_fin] at credit
  let actual (i : Fin p) : Fin (s.card/L+1) :=
    ⟨rank s i/L,Nat.lt_succ_of_le (Nat.div_le_div_right (rank_le ..))⟩
  let high (i : Fin p) : Fin (s.card/L+1) :=
    ⟨b i/L,Nat.lt_succ_of_le (Nat.div_le_div_right ((top i).trans (rank_le ..)))⟩
  have load (j) : (v.filter fun i => actual i = j).card ≤ L := by
    refine (card_le_card (show (v.filter fun i => actual i = j) ⊆ orderBlock s L j.val
      from ?_)).trans (orderBlock_card s pos j.val)
    intro i hi
    exact mem_filter.mpr ⟨part (sub (mem_filter.mp hi).1),congrArg Fin.val (mem_filter.mp hi).2⟩
  obtain ⟨w,wv,cost,tag,width,agree,force⟩ := halfSix_sparse_tags v pos actual high load
  let label (i) := (tag i).val
  have sep : Separate s w label b := by
    intro i z R hi hz hr eq left right
    have same : b i/L = b z/L := congrArg Fin.val (agree i hi z hz (Fin.ext eq))
    have hit : actual R = high i := Fin.ext (le_antisymm (Nat.div_le_div_right right)
      (same.trans_le (Nat.div_le_div_right left)))
    exact congrArg Fin.val (force R hr i hi hit)
  refine ⟨s.card/L+v.card/L+1,?_,w,wv.trans (sub.trans part),?_,label,
    fun i _ => (tag i).isLt,?_,sep,?_⟩
  · have := Nat.div_mul_le_self s.card L
    have := (Nat.div_mul_le_self v.card L).trans (card_le_card (sub.trans part))
    rw [add_mul,add_mul,one_mul]
    omega
  · rw [pow_succ,mul_assoc]
    exact credit.trans (Nat.mul_le_mul_left _ cost)
  · intro j
    by_cases h : ∃ i, label i = j
    · obtain ⟨i,rfl⟩ := h
      refine (card_le_card ?_).trans (width (tag i))
      intro z hz
      exact mem_filter.mpr ⟨(mem_filter.mp hz).1,Fin.ext (mem_filter.mp hz).2⟩
    push Not at h
    simp [h]
  intro j i z R hi hz hr eq left right
  have same : b i/L = b z/L := congrArg Fin.val (agree i hi z hz (Fin.ext eq))
  have di := diff j i (sub (wv hi))
  have dz := diff j z (sub (wv hz))
  have l : a j z/L/g j ≤ rank s R/L/g j := Nat.div_le_div_right (Nat.div_le_div_right left)
  have r : rank s R/L/g j ≤ a j i/L/g j := Nat.div_le_div_right (Nat.div_le_div_right right)
  by_cases zero : k j = 0
  · have hit : actual R = high i := by
      apply Fin.ext
      change rank s R/L = b i/L
      simp only [unit j zero,Nat.div_one] at l r di dz
      omega
    exact congrArg Fin.val (force R hr i hi hit)
  rw [same] at di
  exact (away j (mem_univ _) zero R (wv hr) i (wv hi) (by omega)).elim

end OnlineReachabilityPreservers.RankSchedule
