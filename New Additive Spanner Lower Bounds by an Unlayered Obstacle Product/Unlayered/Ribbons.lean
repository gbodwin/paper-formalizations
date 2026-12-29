import Unlayered.Arc

namespace Unlayered.Annulus
open Finset Outer Base
open scoped Classical
noncomputable section
variable {t : ℝ} {c β : ℕ}

structure Stripes (t : ℝ) (c β : ℕ) where
  vec : Fin c × Fin β → Point
  injective : Function.Injective vec
  fits : ∀ i, Suitable t (vec i)
  gap : ∀ i j, i ≠ j → 24/t^2 ≤ |slope (vec i)-slope (vec j)|
  narrow : ∀ i j, |angle (vec i)-angle (vec j)| ≤ 1/(c : ℝ)^5
  far : ∀ i j, i.1 ≠ j.1 → 1/(c : ℝ)^10 ≤ |angle (vec i)-angle (vec j)|

def rank (i : Fin c × Fin β) := 2*β*i.1.val+i.2.val

theorem rank_lt (i : Fin c × Fin β) : rank i < 2*c*β := by
  have h := Nat.mul_le_mul_left (2*β) (show i.1.val+1 ≤ c from i.1.isLt)
  rw [mul_add,mul_one,mul_right_comm 2 β c] at h
  unfold rank
  omega

theorem ordered {i j : Fin c × Fin β} (h : i.1 < j.1) : rank i + β ≤ rank j := by
  have ht := Nat.mul_le_mul_left (2*β) (show i.1.val+1 ≤ j.1.val from h)
  rw [mul_add,mul_one] at ht
  unfold rank
  omega

theorem rank_inj : Function.Injective (rank (c := c) (β := β)) := by
  intro i j he
  rcases lt_trichotomy i.1 j.1 with h|h|h
  · have := ordered h; have := i.2.isLt;omega
  · unfold rank at he
    rw [h] at he
    exact Prod.ext h (Fin.ext (Nat.add_left_cancel he))
  · have := ordered h; have := i.2.isLt;omega

theorem cross (h : Scale t c β) : 1/(c : ℝ)^10 ≤ (β : ℝ)*(6/t^2) := by
  have hc : 10000 ≤ (c : ℝ) := by exact_mod_cast h.many
  have hp : 0 < (c : ℝ) := by linarith
  have ht : 0 < t := by linarith [h.large]
  have hb : 0 < (β : ℝ) := by exact_mod_cast h.pos
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have h₄ := pow_le_pow_left₀ (by norm_num) hc 4
  linarith only [mul_le_mul_of_nonneg_right h₄ (show 0 ≤ (c : ℝ)^6*β by positivity),
    h.upper,show 0 ≤ (c : ℝ)^6*β by positivity]

def chooseStripes (h : Scale t c β) (U : Arc t c β) : Stripes t c β :=
  let ht : 0 < t := by linarith [h.large]
  let f := fun i : Fin c × Fin β =>
    (⟨rank i,(rank_lt i).trans_le (U.amount ht)⟩ : Fin U.angles.card)
  let v := fun i => U.point (f i)
  have inj : Function.Injective v := by
    intro i j he
    have hh : U.sorted (f i) = U.sorted (f j) := by
      rw [← (U.spec _).2,← (U.spec _).2]; exact congrArg angle he
    exact rank_inj (congrArg Fin.val (U.sorted.injective hh))
  have far (i j : Fin c × Fin β) (hh : i.1 < j.1) :
      1/(c : ℝ)^10 ≤ angle (v j)-angle (v i) := by
    have hs := ordered hh
    have hd : (β : ℝ) ≤ (rank j : ℝ) - rank i := by
      rw [le_sub_iff_add_le,add_comm];exact_mod_cast hs
    unfold v
    rw [(U.spec _).2,(U.spec _).2]
    exact (cross h).trans ((mul_le_mul_of_nonneg_right hd (by positivity)).trans
      (U.spacing (f i).isLt (f j).isLt (show rank i ≤ rank j by omega)))
  { vec := v
    injective := inj
    fits := fun i => U.fits _ (U.spec (f i)).1
    gap := fun i j hn => U.slopes _ (U.spec (f i)).1 _ (U.spec (f j)).1 (inj.ne hn)
    narrow := fun i j => U.narrow (by have := h.many;omega) (U.spec (f i)).1 (U.spec (f j)).1
    far := by
      intro i j hn
      rcases lt_or_gt_of_ne hn with hl|hl
      · rw [abs_sub_comm];exact (far i j hl).trans (le_abs_self _)
      · exact (far j i hl).trans (le_abs_self _) }

namespace Stripes
variable (U : Stripes t c β)
def all := univ.image U.vec
def stripe (i : Fin c) := univ.image fun j => U.vec (i,j)

theorem cardinal : U.all.card = c*β := by
  rw [all,card_image_of_injective _ U.injective,card_univ,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_fin]

theorem same_size (i : Fin c) : (U.stripe i).card = β := by
  rw [stripe,card_image_of_injective _ (fun _ _ h => (Prod.mk.inj (U.injective h)).2),
    card_univ,Fintype.card_fin]

theorem partition : U.all = univ.biUnion U.stripe := by
  ext p
  simp [all,stripe]

theorem disjoint :
    ((univ : Finset (Fin c)) : Set (Fin c)).PairwiseDisjoint U.stripe := by
  intro i _ j _ hij
  apply Finset.disjoint_left.mpr
  intro p hp hq
  obtain ⟨a,_,rfl⟩ := mem_image.mp hp
  obtain ⟨b,_,he⟩ := mem_image.mp hq
  exact hij (Prod.mk.inj (U.injective he.symm)).1

theorem support (ht : 1000 ≤ t) (i : Fin c × Fin β) :
    Exposes (U.all : Set Point) (U.vec i) (U.vec i).1 (U.vec i).2 := by
  have hh {p : Point} (hp : p ∈ U.all) : Suitable t p := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hp
    exact U.fits j
  apply exposed (D := ⌊2*t^2⌋) (fun _ hp => ⟨(hh hp).bend.1,(hh hp).bend.2.1⟩)
    (fun _ hp _ hq => spread ht (hh hp) (hh hq)) _ (mem_image_of_mem _ (mem_univ i))
  intro p hp q hq hn
  obtain ⟨j,_,rfl⟩ := mem_image.mp hp
  obtain ⟨k,_,rfl⟩ := mem_image.mp hq
  exact gap_chord ht (U.fits j) (U.fits k) (U.gap j k (fun h => hn (congrArg _ h)))

end Stripes

/-- Lemma 8. The joint scale makes the stripe width an integer parameter
and enforces the relation between c and the outer radius. -/
theorem lemma8 (h : Scale t c β) :
    ∃ U : Stripes t c β, Strong (U.all : Set Point) ∧ U.all.card = c*β ∧
      (∀ i, (U.stripe i).card = β) ∧ U.all = univ.biUnion U.stripe ∧
      ((univ : Finset (Fin c)) : Set (Fin c)).PairwiseDisjoint U.stripe := by
  obtain ⟨A⟩ := arc h
  let U := chooseStripes h A
  refine ⟨U,strong_of_exposed ?_,U.cardinal,U.same_size,U.partition,U.disjoint⟩
  intro p hp
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  exact ⟨_,_,U.support h.large i⟩
end
end Unlayered.Annulus
