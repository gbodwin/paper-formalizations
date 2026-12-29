import WeightedAdditive.LongTrial
open Finset
open scoped Classical
noncomputable section
namespace WA.LongExample
open N
variable {q b : ℕ}
local notation "I" => Fin (q+2)
local notation "U" => N q b
local notation "G" => graph q b
local notation "H" => base q b
local notation "s₀" => v (0 : Fin (q+2))
local notation "t₀" => v (Fin.last (q+1))
def leftRoots (R : Finset U) := univ.filter fun i => root false i ∈ R

theorem forcedStars {O : Finset U → Ed U} (h : HasTrees G O)
    (R : Finset U) : #(leftRoots R)*b ≤ #(O R) := by
  let f := fun p : Fin b × Fin b => s((root true p.2 : U),root false p.1)
  have inj : Function.Injective f := by
    rintro ⟨i,j⟩ ⟨k,l⟩ e
    simp [f] at e
    exact Prod.ext e.2 e.1
  have sub' : ((leftRoots R) ×ˢ (univ : Finset (Fin b))).image f ⊆ O R := by
    intro e he
    obtain ⟨⟨i,j⟩,hp,rfl⟩ := mem_image.mp he
    have hr := (mem_filter.mp (mem_product.mp hp).1).2
    have ne : (root false i : U) ≠ root true j := by simp
    obtain ⟨_,le,A,T,path⟩ := (h R (root false i) hr (root true j)
      (connected _ _)).rev
    have inc : A ⊆ O R := sdiff_eq_empty_iff_subset.mp
      (card_eq_zero.mp (Nat.eq_zero_of_le_zero path.cost))
    have ed := (adjacent (q := q) i j).1
    have bound : dist G (root true j) (root false i) ≤ 1 :=
      (Can.edge (sub ed) (sub ed)).rev.lower
    rw [unique ne (le.trans bound) path] at inc
    change s((root true j : U),root false i) ∈ O R
    rw [Sym2.eq_swap (a := root true j)]
    exact singleton_subset_iff.mp inc
  have ct := card_le_card sub'
  rwa [card_image_of_injective _ inj,card_product,card_univ,Fintype.card_fin] at ct

theorem expectedForced {O : Finset U → Ed U}
    (h : HasTrees G O) (r : Rate) :
    (b:ℝ)*r.p*b ≤ (bern U r).avg (fun R => (#(O R):ℝ)) := by
  let μ := bern U r
  have count : μ.avg (fun R => (#(leftRoots R):ℝ)) = b*r.p := by
    have eq : ∀ R : Finset U, (#(leftRoots R):ℝ) =
        ∑ i : Fin b, ind (root false i ∈ R) := fun _ => ind_card _ _
    rw [funext eq,μ.summation univ (fun i R => ind (root false i ∈ R))]
    change (∑ i : Fin b, (bern U r).prob (fun R => root false i ∈ R)) = _
    simp [single_prob]
  rw [← count,← μ.scale]
  exact μ.mono (fun R => by exact_mod_cast forcedStars h R)


theorem scales (C cutoff : ℕ) :
    ∃ q b : ℕ, cutoff < q ∧ 0 < q ∧ 16*C < q^2 ∧
      (q+2)*(q^2+1)+2*b = q^5 ∧ q^5 ≤ 4*b ∧ q^7 ≤ b^2 := by
  let t := 16*C+cutoff+2
  let q := 2*t
  have hq : 4 ≤ q := by unfold q t; omega
  have first : (q+2)*(q^2+1) ≤ 4*q^3 := by
    apply le_trans (Nat.mul_le_mul (show q+2 ≤ 2*q by omega)
      (show q^2+1 ≤ 2*q^2 by have : 0 < q^2 := (by positivity); omega))
    apply le_of_eq
    ring
  have second : 4*q^3 ≤ q^4 := by rw [pow_succ' q 3]; exact Nat.mul_le_mul_right _ hq
  have third : 4*q^4 ≤ q^5 := by rw [pow_succ' q 4]; exact Nat.mul_le_mul_right _ hq
  let b := 16*t^5-(t+1)*(q^2+1)
  have big : (q+2)*(q^2+1)+2*b = q^5 := by
    have f : q^5 = 2*(16*t^5) := by unfold q; ring
    have g : (q+2)*(q^2+1) = 2*((t+1)*(q^2+1)) := by unfold q; ring
    unfold b
    omega
  have pow : 16*C < q^2 := by
    have h := Nat.le_self_pow (by decide : 2 ≠ 0) q
    unfold q t at *
    omega
  refine ⟨q,b,by unfold q t; omega,by omega,pow,big,by omega,?_⟩
  have qb : q^4 ≤ b := by omega
  apply le_trans _ (Nat.pow_le_pow_left qb 2)
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by decide)

theorem excess {C : ℕ} (hq : 0 < q) (hc : 16*C < q^2) (hb : q^5 ≤ 4*b)
    {O : Finset U → Ed U} (h : HasTrees G O) :
    (C:ℝ)*(q:ℝ)^7 < (bern U (rate ((q^2)^2) (q^5))).avg (fun R => (#(O R):ℝ)) := by
  let r := rate ((q^2)^2) (q^5)
  have eq : r.p * (q:ℝ)^5 = (q:ℝ)^4 := by
    have p : 0 < (q:ℝ)^5 := by positivity
    have small : (q:ℝ)^4 ≤ (q:ℝ)^5 := by
      exact_mod_cast (Nat.pow_le_pow_right hq (by decide : 4 ≤ 5))
    simp only [r,rate,Nat.cast_pow,← pow_mul]
    rw [min_eq_left ((div_le_iff₀ p).mpr (by simpa using small)),div_mul_cancel₀ _ p.ne']
  have lb : (q:ℝ)^5 ≤ 4*b := by exact_mod_cast hb
  have le := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) lb 2) r.lo
  have bound : (q:ℝ)^9 ≤ 16*((b:ℝ)*r.p*b) := by
    calc
      _ = (q:ℝ)^4*(q:ℝ)^5 := by ring
      _ = ((q:ℝ)^5)^2*r.p := by rw [← eq]; ring
      _ ≤ _ := le.trans (by apply le_of_eq; ring)
  have cc : 16*(C:ℝ) < (q:ℝ)^2 := by exact_mod_cast hc
  apply lt_of_lt_of_le _ (expectedForced h r)
  linarith [mul_lt_mul_of_pos_right cc (by positivity : 0 < (q:ℝ)^7)]


end WA.LongExample
