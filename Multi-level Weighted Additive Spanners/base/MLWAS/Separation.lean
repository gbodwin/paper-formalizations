import MLWAS.Uniform
namespace MLWAS.Continuous
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {G : Graph V} {H F K : Edges V} {x y z : V}
  {S : Finset V} {d t i j : ℝ} {a b k c N : ℕ} {D : Trip G}
open Repair (hits bits imageOf avoids smallSets small_count small_mem pow_bits avoid_card
  hits_le in_avoid repeat_bound union_bound hubBits sample_size sample_sub Weights)


def Separated (G : Graph V) (δ : ℝ) :=
  ∀ x y, ∀ i ∈ dates G x y, ∀ j ∈ dates G x y, i < j → i + δ ≤ j

theorem bins {δ : ℝ} (pos : 0 < δ) (sep : Separated G δ) (w : 2*G.W < N*δ)
    (x y : V) : (dates G x y).card ≤ N := by
  let z := dist0 G x y
  have lo : ∀ t ∈ dates G x y, z ≤ t := fun _ h =>
    (dist0_spec ⟨_,le_rfl,(dates_iff.mp h).1⟩).2
  let code := fun t => ⌊(t-z)/δ⌋₊
  have ord : ∀ i ∈ dates G x y, ∀ j ∈ dates G x y, i < j → code i < code j := by
    intro i hi j hj lt
    have v := Nat.floor_le (div_nonneg (sub_nonneg.mpr (lo _ hi)) pos.le)
    have u := Nat.lt_floor_add_one ((j-z)/δ)
    have r := sep x y i hi j hj lt
    have s : ((code i):ℝ)+1 ≤ (j-z)/δ := by
      apply (add_le_add_left v 1).trans
      field_simp
      linarith
    exact Nat.cast_lt.mp (lt_of_add_lt_add_right (s.trans_lt u))
  conv_rhs => rw [← card_range N]
  apply card_le_card_of_injOn code
  · intro t h
    have ti := (dates_iff.mp h).2
    apply mem_range.mpr
    unfold code
    exact (Nat.floor_lt (div_nonneg (sub_nonneg.mpr (lo _ h)) pos.le)).mpr
      ((div_lt_iff₀ pos).mpr (by unfold z; linarith))
  · intro a ha b hb he
    exact le_antisymm (le_of_not_gt fun h => (ord _ hb _ ha h).ne he.symm)
      (le_of_not_gt fun h => (ord _ ha _ hb h).ne he)

theorem separated_width [Fintype V] {δ : ℝ} (pos : 0 < δ) (sep : Separated G δ)
    (w : 2*G.W < N*δ) : width G ≤ N+1 :=
  Nat.succ_le_succ (Finset.sup_le fun p _ => bins pos sep w p.1 p.2)

def needle (n : ℕ) : Graph (Fin 3) where
  E := {s(0,1),s(1,2)}
  w e := if e = s(0,1) then 1 / ((n:ℝ)+1) else 1
  W := 1
  pos := zero_le_one
  loopless x := by simp; grind
  bounds _ _ := by
    split
    · exact ⟨by positivity,(div_le_one (by positivity)).mpr (by simp)⟩
    exact ⟨zero_lt_one,le_rfl⟩

theorem cycles (n r : ℕ) :
    Walk (needle n) (needle n).E 0 0 ((r:ℝ)*(2/(n+1:ℝ))) := by
  induction r with
  | zero => simp; exact .nil _
  | succ r ih =>
    have e : s((0:Fin 3),1) ∈ (needle n).E := by simp [needle]
    have u := Walk.edge (G := needle n) e
    convert (u.append u.rev).append ih using 1
    simp [needle]
    ring

theorem many_times (n : ℕ) : n+1 < width (needle n) := by
  let G := needle n
  have p : 0 < (2:ℝ)/(n+1:ℝ) := by positivity
  have a := date_count G 0 0
  apply lt_of_le_of_lt _ a
  rw [← card_range (n+1)]
  apply card_le_card_of_injOn (fun r : ℕ => (r:ℝ)*(2/(n+1:ℝ)))
  · intro r hr
    have u : (r:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hr)
    have t := (dist0_spec (G := G) (x := 0) (y := 0) (i := 0) ⟨_,le_rfl,.nil _⟩).1
    have b := nonneg Subset.rfl t
    refine dates_iff.mpr ⟨cycles n r,?_⟩
    change _ ≤ dist0 G 0 0 + 2*(1:ℝ)
    apply le_trans _ (le_add_of_nonneg_left b)
    dsimp
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  · intro a _ b _ e
    exact Nat.cast_injective (mul_right_cancel₀ p.ne' e)

end
end MLWAS.Continuous

