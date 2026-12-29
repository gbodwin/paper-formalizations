import Obstacle.Sphere
namespace VeryFaulty.Unit.Density
open Finset
open scoped Classical
variable {I J K U : Type}

theorem mul_sum {A B : Type} [Semiring B] (s : Finset A) (v : B) (f : A → B) :
    v * (∑ i ∈ s, f i) = ∑ i ∈ s, v * f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih => rw [sum_insert h,sum_insert h,mul_add,ih]

def pair (F : Finset K) (a b : K → ℤ) := ∑ k ∈ F, a k * b k

def elimRow (x a : K → ℤ) (k : K) (l : K) := x k * a l - a k * x l

theorem eliminate [DecidableEq K] {F : Finset K} {k : K} {x a b : K → ℤ}
    (hk : k ∈ F) (hne : x k ≠ 0) (zero : pair F x b = 0) :
    pair (F.erase k) (elimRow x a k) b = 0 ↔ pair F a b = 0 := by
  have eq : pair (F.erase k) (elimRow x a k) b = x k * pair F a b - a k * pair F x b := by
    unfold pair
    rw [sum_erase_eq_sub hk,show elimRow x a k k = 0 by unfold elimRow; ring,
      zero_mul,sub_zero,mul_sum,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    unfold elimRow; ring
  rw [eq,zero,mul_zero,sub_zero,mul_eq_zero,or_iff_right hne]

variable [Fintype I] (R : I → J → Prop)
noncomputable def rows (j : J) : Finset I := univ.filter (fun i => R i j)
noncomputable def mass (T : Finset J) := ∑ j ∈ T, (rows R j).card
noncomputable def hits (L : Finset I) (T : Finset J) := ∑ i ∈ L, (T.filter (R i)).card

theorem swap (T : Finset J) : mass R T = hits R univ T := by
  unfold mass hits rows
  simp only [card_filter]
  exact sum_comm

theorem prune {T : Finset J} {q : ℕ} (hi : 0 < Fintype.card I)
    (dense : Fintype.card I * T.card ≤ q * mass R T) :
    ∃ X : Finset J, X ⊆ T ∧ T.card ≤ 2*q*X.card ∧
      ∀ j ∈ X, Fintype.card I ≤ 2*q*(rows R j).card := by
  let S := Fintype.card I
  let good := fun j => S ≤ 2*q*(rows R j).card
  let X := T.filter good
  refine ⟨X,filter_subset _ _,?_,fun _ h => (mem_filter.mp h).2⟩
  have d : 2*q*mass R T ≤ T.card*S + X.card*(2*q*S) := by
    unfold mass
    rw [mul_sum,show T.card*S = ∑ _j ∈ T, S by simp,
      show X.card*(2*q*S) = ∑ _j ∈ X, 2*q*S by simp]
    unfold X
    rw [sum_filter,← sum_add_distrib]
    apply sum_le_sum
    intro j _
    have z : 2*q*(rows R j).card ≤ 2*q*S := Nat.mul_le_mul_left _ (card_le_univ _)
    split
    · omega
    · omega
  apply Nat.le_of_mul_le_mul_left _ hi
  change S*T.card ≤ S*(2*q*X.card)
  change S*T.card ≤ _ at dense
  rw [mul_assoc,mul_comm T.card,show X.card*(2*q*S) = S*(2*q*X.card) by ring] at d
  omega

variable [Fintype U] (lab : I → J → U)
def Compatible (F : Finset K) (a : I → K → ℤ) (b : J → K → ℤ) (T : Finset J) :=
  (∀ i j, j ∈ T → R i j → pair F (a i) (b j) = 0) ∧
  ∀ i j u v, j ∈ T → v ∈ T → R i j → R u v →
    pair F (a i) (b v) = 0 → pair F (a u) (b j) = 0 →
    lab i j = lab u v → i = u ∧ j = v

omit [Fintype I] in
theorem flatCount {F : Finset K} {a : I → K → ℤ} {b : J → K → ℤ} {T : Finset J}
    (h : Compatible R lab F a b T) (L : Finset I) (hl : ∀ i ∈ L, ∀ k ∈ F, a i k = 0) :
    hits R L T ≤ Fintype.card U := by
  have z (i) (hi : i ∈ L) (j) : pair F (a i) (b j) = 0 := by
    apply sum_eq_zero
    intro k hk
    rw [hl i hi k hk,zero_mul]
  unfold hits
  rw [← card_sigma (σ := fun _ => J),← card_univ]
  apply card_le_card_of_injOn (fun p => lab p.1 p.2) (fun _ _ => mem_univ _)
  rintro ⟨i,j⟩ hij ⟨u,v⟩ huv e
  obtain ⟨hi,hj,r⟩ := (show i ∈ L ∧ j ∈ T ∧ R i j by simpa using hij)
  obtain ⟨hu,hv,s⟩ := (show u ∈ L ∧ v ∈ T ∧ R u v by simpa using huv)
  obtain ⟨rfl,rfl⟩ := h.2 i j u v hj hv r s (z i hi v) (z u hu j) e
  rfl

theorem bound {q : ℕ} {F : Finset K} {a : I → K → ℤ} {b : J → K → ℤ}
    {T : Finset J} (h : Compatible R lab F a b T)
    (high : ∀ j ∈ T, Fintype.card I ≤ 2*q*(rows R j).card) :
    Fintype.card I*T.card ≤ (4*q)^(F.card+1)*Fintype.card U := by
  induction F using Finset.strongInductionOn generalizing T a with
  | _ F ih =>
  let S := Fintype.card I
  let B := fun i => ∃ k ∈ F, a i k ≠ 0
  let L := univ.filter (fun i => ¬ B i)
  let H := univ.filter B
  have allHits : S*T.card ≤ 2*q*(hits R H T + hits R L T) := by
    have hh : S*T.card ≤ 2*q*mass R T := by
      unfold mass
      rw [mul_sum,mul_comm S,show T.card*S = ∑ _j ∈ T, S by simp]
      exact sum_le_sum high
    rw [swap] at hh
    unfold H L hits
    rw [sum_filter_add_sum_filter_not]
    exact hh
  by_cases enough : S*T.card ≤ 4*q*hits R L T
  · have l : hits R L T ≤ Fintype.card U := flatCount R lab h L (by
      intro i hi k hk
      by_contra ne
      exact (mem_filter.mp hi).2 ⟨k,hk,ne⟩)
    exact enough.trans (Nat.mul_le_mul (Nat.le_pow (by omega)) l)
  have nonempty : H.Nonempty := by
    by_contra! e
    have z : hits R H T = 0 := by simp [hits,e]
    rw [z,zero_add,show 2*q*hits R L T = 2*(q*hits R L T) by ring] at allHits
    rw [show 4*q*hits R L T = 4*(q*hits R L T) by ring] at enough
    omega
  have many : S*T.card ≤ 4*q*hits R H T := by
    rw [mul_add,show 2*q*hits R H T = 2*(q*hits R H T) by ring,
      show 2*q*hits R L T = 2*(q*hits R L T) by ring] at allHits
    rw [show 4*q*hits R L T = 4*(q*hits R L T) by ring] at enough
    rw [show 4*q*hits R H T = 4*(q*hits R H T) by ring]
    omega
  have avg : (∑ _i ∈ H, T.card) ≤ ∑ i ∈ H, 4*q*(T.filter (R i)).card := by
    rw [← mul_sum,show (∑ _i ∈ H, T.card) = H.card*T.card by simp]
    exact (Nat.mul_le_mul_right _ (card_le_univ _)).trans many
  obtain ⟨i,hi,large⟩ := exists_le_of_sum_le nonempty avg
  obtain ⟨k,hk,nz⟩ := (mem_filter.mp hi).2
  let X := T.filter (R i)
  let c := fun u => elimRow (a i) (a u) k
  have eq (u j) (hj : j ∈ X) : pair (F.erase k) (c u) (b j) = 0 ↔ pair F (a u) (b j) = 0 :=
    eliminate hk nz (h.1 i j (mem_filter.mp hj).1 (mem_filter.mp hj).2)
  have next : Compatible R lab (F.erase k) c b X :=
    ⟨fun u j hj r => (eq u j hj).mpr (h.1 u j (mem_filter.mp hj).1 r),
      fun u j w v hj hv r s e f => h.2 u j w v (mem_filter.mp hj).1 (mem_filter.mp hv).1 r s
        ((eq u v hv).mp e) ((eq w j hj).mp f)⟩
  have recStep := ih (F.erase k) (erase_ssubset hk) next
    (fun j hj => high j (mem_filter.mp hj).1)
  rw [card_erase_add_one hk] at recStep
  calc
    _ ≤ S*(4*q*X.card) := Nat.mul_le_mul_left _ large
    _ = 4*q*(S*X.card) := by ring
    _ ≤ 4*q*((4*q)^F.card*Fintype.card U) := Nat.mul_le_mul_left _ recStep
    _ = _ := by ring

theorem density {q : ℕ} {F : Finset K} {a : I → K → ℤ} {b : J → K → ℤ}
    {T : Finset J} (h : Compatible R lab F a b T)
    (dense : Fintype.card I*T.card ≤ q*mass R T) :
    Fintype.card I*T.card ≤ (4*q)^(F.card+2)*Fintype.card U := by
  by_cases hi : 0 < Fintype.card I
  · obtain ⟨X,sub,large,high⟩ := prune R hi dense
    -- This subfamily needs to stay inside the original target set.
    have c : Compatible R lab F a b X :=
      ⟨fun i j hj => h.1 i j (sub hj),fun i j u v hj hv => h.2 i j u v (sub hj) (sub hv)⟩
    have step := bound R lab c high
    calc
      _ ≤ Fintype.card I*(4*q*X.card) :=
        Nat.mul_le_mul_left _ (large.trans (Nat.mul_le_mul_right _ (by omega)))
      _ = 4*q*(Fintype.card I*X.card) := by ring
      _ ≤ 4*q*((4*q)^(F.card+1)*Fintype.card U) := Nat.mul_le_mul_left _ step
      _ = _ := by ring
  rw [show Fintype.card I = 0 by omega,zero_mul]
  exact Nat.zero_le _
end VeryFaulty.Unit.Density
