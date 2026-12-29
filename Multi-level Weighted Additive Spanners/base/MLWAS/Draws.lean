import MLWAS.Thick
namespace MLWAS.Repair
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {G : Graph V} {H F K : Edges V} {x y z : V}
  {S : Finset V} {d t i j a b k c N : ℕ} {D : Trip G}

variable {α β : Type} [Fintype α] {m r h l : ℕ}

def bits (n : ℕ) := Nat.log 2 n + 1
theorem pow_bits (n : ℕ) : n < 2^bits n := Nat.lt_pow_succ_log_self (by decide) _

def smallSets (α : Type) [Fintype α] (m : ℕ) :=
  (range (m+1)).biUnion fun j => (univ : Finset α).powersetCard j

theorem small_mem {s : Finset α} (h : s.card ≤ m) : s ∈ smallSets α m :=
  mem_biUnion.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le h),mem_powersetCard.mpr
    ⟨subset_univ _,rfl⟩⟩

theorem small_count (α : Type) [Fintype α] (m : ℕ) :
    (smallSets α m).card ≤ (2*(Fintype.card α + 1))^m := by
  apply card_biUnion_le.trans
  rw [mul_pow]
  apply le_trans _ (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := m)))
  have le : ∀ i ∈ range (m+1), ((univ : Finset α).powersetCard i).card ≤
      (Fintype.card α+1)^m := by
    intro i hi
    rw [card_powersetCard,card_univ]
    apply (Nat.choose_le_pow ..).trans
    exact (Nat.pow_le_pow_left (Nat.le_succ _) i).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_of_lt_succ (mem_range.mp hi)))
  simpa only [smul_eq_mul,card_range] using
    sum_le_card_nsmul _ (fun i => ((univ : Finset α).powersetCard i).card) _ le

/-- Independent uniform index draws, represented by the entire finite sample space. -/
def imageOf (draw : α → β) (w : Fin r → α) := univ.image (draw ∘ w)
def avoids (draw : α → β) (r : ℕ) (U : Finset β) :=
  univ.filter fun w : Fin r → α => Disjoint U (imageOf draw w)

theorem avoid_card (draw : α → β) (r : ℕ) (U : Finset β) :
    (avoids draw r U).card ≤ (Fintype.card α - hits draw U)^r := by
  let A := univ.filter fun i : α => draw i ∉ U
  have e : A.card = Fintype.card α - hits draw U := by
    have q := card_filter_add_card_filter_not (s := univ) fun i => draw i ∈ U
    rw [card_univ] at q
    change hits draw U + A.card = _ at q
    omega
  let f : ↥(avoids draw r U) → (Fin r → ↥A) := fun w i =>
    ⟨w.val i,mem_filter.mpr ⟨mem_univ _,fun h =>
      disjoint_left.mp (mem_filter.mp w.property).2 h (mem_image.mpr ⟨i,mem_univ _,rfl⟩)⟩⟩
  have inj : Function.Injective f := by
    intro w v he
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val (congrFun he i)
  have z := Fintype.card_le_of_injective f inj
  simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,e] using z

theorem bernoulli (u v l : ℕ) : (u+l*v)*u^l ≤ u*(u+v)^l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ,pow_succ]
    calc
      _ ≤ (u+l*v)*u^l*(u+v) := by
        convert Nat.le_add_right ((u+(l+1)*v)*(u^l*u)) (l*v*v*u^l) using 1
        ring
      _ ≤ _ := by rw [← mul_assoc u]; exact Nat.mul_le_mul_right _ ih

theorem halve (hm : m ≤ N) (h : N ≤ l*m) (hl : 0 < l) :
    2*(N-m)^l ≤ N^l := by
  by_cases he : m = N
  · simp [he,zero_pow hl.ne']
  have lt : 0 < N-m := by omega
  have b := bernoulli (N-m) m l
  rw [Nat.sub_add_cancel hm] at b
  apply Nat.le_of_mul_le_mul_left _ lt
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ (by omega : (N-m)*2 ≤ N-m+l*m)).trans b

theorem repeat_bound {b : ℕ} (hm : m ≤ N) (heavy : N*k ≤ h*m)
    (hk : 0 < k) (hn : 0 < N) :
    (N-m)^(2*h*b) * 2^(b*k) ≤ N^(2*h*b) := by
  let l := h/k+1
  have le : k ≤ h := Nat.le_of_mul_le_mul_left (heavy.trans
    ((Nat.mul_le_mul_left h hm).trans_eq (Nat.mul_comm ..))) hn
  have low : h ≤ l*k := (Nat.lt_mul_div_succ h hk).le.trans_eq (mul_comm ..)
  have high : l*k ≤ 2*h := by
    dsimp [l]
    rw [Nat.add_mul,one_mul]
    have := Nat.div_mul_le_self h k
    omega
  have h1 : N ≤ l*m := by
    apply Nat.le_of_mul_le_mul_right _ hk
    exact heavy.trans ((Nat.mul_le_mul_right _ low).trans_eq (by ring))
  have h2 : l*(b*k) ≤ 2*h*b := by
    rw [show l*(b*k) = l*k*b by ring]
    exact Nat.mul_le_mul_right _ high
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le h2
  rw [hj,pow_add,pow_add,mul_right_comm,pow_mul (N-m) l,pow_mul N l,← mul_pow]
  apply Nat.mul_le_mul _ (Nat.pow_le_pow_left (Nat.sub_le ..) _)
  rw [mul_comm ((N-m)^l)]
  exact Nat.pow_le_pow_left (halve hm h1 (Nat.succ_pos _)) _

end
end MLWAS.Repair
