import ReachabilityPreservers.Prizes
namespace ReachabilityPreservers.MDGC
open Finset Density
variable {V : Type*} [LinearOrder V] {h : ℕ} {t : Tree V} {G Q D : Graph V} {r : V}

def key (i : (V × V) × Bool) : Label V :=
  (i.2,if i.2 then i.1.2 else i.1.1)

def items (D : Graph V) := D ×ˢ (univ : Finset Bool)

def plan (D : Graph V) (M : ℚ) (t : Tree V) :=
  choose (items D) key (D.card : ℚ) (fun _ => 4*M) t

omit [LinearOrder V] in
theorem split_pair (D : Graph V) (w : (V × V) × Bool → ℚ) :
    (∑ i ∈ items D, w i) = ∑ p ∈ D, (w (p,false) + w (p,true)) := by
  rw [items,sum_product]
  exact sum_congr rfl fun p _ => by
    rw [show (univ : Finset Bool) = {false,true} by decide,sum_pair (by decide)]

theorem reward (D : Graph V) {M : ℚ} (m : 0 < M) (e : cost t ≤ M) (ok : Valid h t)
    (hitBoth : ∀ p ∈ D, 3/4 ≤ hit (false,p.1) t ∧ 3/4 ≤ hit (true,p.2) t) :
    5*M*D.card ≤ score (items D) key D.card (fun _ => 4*M) (plan D M t) := by
  apply le_trans _ (earned _ _ _ ok (Nat.cast_nonneg _) _)
  unfold value
  rw [split_pair]
  have b : (∑ _p ∈ D, 6*M) ≤
      ∑ p ∈ D, (4*M*hit (key (p,false)) t + 4*M*hit (key (p,true)) t) := by
    apply sum_le_sum
    intro p hp
    change 6*M ≤ 4*M*hit (false,p.1) t + 4*M*hit (true,p.2) t
    obtain ⟨l,u⟩ := hitBoth _ hp
    linarith [mul_le_mul_of_nonneg_left l m.le,mul_le_mul_of_nonneg_left u m.le]
  rw [sum_const,nsmul_eq_mul] at b
  linarith [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α := ℚ) D.card)]

variable [Fintype V]

theorem gain_bound {p : Pick V} (v : Realized G r ∅ p) (sub : D ⊆ Q) {M : ℚ} (m : 0 < M) :
    gain (items D) key (fun _ => 4*M) p ≤ 4*M*D.card + 4*M*(served Q p.edges).card := by
  have step (a : V × V) (ha : a ∈ D) :
      ((if key (a,false) ∈ p.labels then 4*M else 0) +
        if key (a,true) ∈ p.labels then 4*M else 0) ≤
      4*M+(if a ∈ served Q p.edges then 4*M else 0) := by
    have imp (l : key (a,false) ∈ p.labels) (u : key (a,true) ∈ p.labels) :
        a ∈ served Q p.edges := by
      have x : Reach (∅ ∪ p.edges) a.1 r := v.2 _ l
      have y : Reach (∅ ∪ p.edges) r a.2 := v.2 _ u
      exact mem_filter.mpr ⟨sub ha,(Search.from_spec _ _ _).mpr (by simpa using x.trans y)⟩
    by_cases l : key (a,false) ∈ p.labels
    · by_cases u : key (a,true) ∈ p.labels
      · simp [l,u,imp l u]
      simp only [l,u,↓reduceIte];split <;> linarith
    simp only [l,↓reduceIte];split <;> split <;> linarith
  unfold gain
  rw [split_pair]
  apply (sum_le_sum step).trans
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_comm _ (4*M),
    mul_comm _ (4*M)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (card_le_card fun _ hx => (mem_filter.mp hx).2)) (by positivity))

theorem both (ok : Valid h t) (sound : Sound G r ∅ t) (sub : D ⊆ Q) (ne : D.Nonempty)
    {M : ℚ} (m : 0 < M) (e : cost t ≤ M)
    (hitBoth : ∀ p ∈ D, 3/4 ≤ hit (false,p.1) t ∧ 3/4 ≤ hit (true,p.2) t) :
    let A := (plan D M t).edges
    valid G Q A ∧ (A.card:ℚ)*D.card ≤ 4*M*(served Q A).card := by
  let p := plan D M t
  have v : Realized G r ∅ p := valid_choice _ _ _ sound _
  have l := reward D m e ok hitBoth
  have u := gain_bound v sub m
  unfold score at l
  change _ ≤ gain _ _ _ p - _ at l
  have b : 0 < M*(D.card : ℚ) := mul_pos m (Nat.cast_pos.mpr (card_pos.mpr ne))
  refine ⟨⟨v.1,?_⟩,?_⟩
  · change 0 < (served Q p.edges).card
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,mul_zero] at u
    have z := mul_nonneg (Nat.cast_nonneg (α := ℚ) D.card)
      (Nat.cast_nonneg (α := ℚ) p.edges.card)
    change _ ≤ _ - (D.card:ℚ)*p.edges.card at l
    linarith
  · change (p.edges.card:ℚ)*D.card ≤ 4*M*(served Q p.edges).card
    change _ ≤ _ - (D.card:ℚ)*p.edges.card at l
    linarith
end ReachabilityPreservers.MDGC
