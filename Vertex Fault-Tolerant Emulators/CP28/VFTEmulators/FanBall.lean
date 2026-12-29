import VFTEmulators.FanRotate
namespace VFTEmulators.Gadget
open Finset N FilterFan
open scoped Classical ENNReal
noncomputable section
variable {m p : ℕ} (J : Net m) (R : Finset (Coin (N m p)))

def near : N m p → Finset (N m p)
  | .a i => (J.filter fun b => b.1 = i).image fun b => y b.2
  | .y i => (J.filter fun b => b.2 = i).image fun b => a b.1
  | _ => ∅
def fieldV : N m p → Prop | .a _ | .y _ => True | _ => False
theorem nextNear {b c : N m p} (hb : fieldV b) (g : Adj (K J p) b c) :
    c ∈ near J b ∧ fieldV c := by
  obtain ⟨a1,cl⟩ := mem_filter.mp g.2
  have pos := (mem J b c).mp a1
  have clean : c ∉ cut m p := fun e => cl _ e (by simp)
  cases b <;> simp [fieldV] at hb <;> cases c <;> simp [cut,tag] at pos clean
  · rename_i i j
    exact ⟨mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨by split at pos <;> simp_all,rfl⟩,rfl⟩,trivial⟩
  rename_i j i
  exact ⟨mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨by split at pos <;> simp_all,rfl⟩,rfl⟩,trivial⟩

def ball (i : N m p) : ℕ → Finset (N m p)
 | 0 => {i}
 | n+1 => insert i ((near J i).biUnion fun b => ball b n)
theorem boundBall {h : ℕ} (cap : Cap J h) (n : ℕ) (i : N m p) :
    (ball J i n).card ≤ (h+1)^n := by
  induction n generalizing i with
  | zero => simp [ball]
  | succ n ih =>
    have g : (near J i).card ≤ h := by
      cases i <;> simp [near]
      · exact card_image_le.trans (cap.1 _)
      exact card_image_le.trans (cap.2 _)
    rw [ball,pow_succ,mul_add,mul_one,mul_comm _ h]
    apply (card_insert_le ..).trans
    apply Nat.add_le_add _ (Nat.one_le_pow n _ (by omega))
    apply card_biUnion_le.trans
    exact (sum_le_sum (s := near J i) (fun b _ => ih b)).trans (by simpa using g)
theorem close {b c : N m p} (hb : fieldV b) {q : ℝ≥0∞}
    (path : Route (K J p) unitW ∅ b c q) (n : ℕ) (h : q ≤ n) : c ∈ ball J b n := by
  induction path generalizing n with
  | nil => cases n <;> simp [ball]
  | @cons d f g val _ e _ ih =>
    obtain ⟨u,z⟩ := nextNear J hb e
    change 1 + val ≤ _ at h
    cases n with
    | zero => simp at h
    | succ n =>
      rw [Nat.cast_succ,add_comm (n : ℝ≥0∞)] at h
      rw [ball]
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨f,u,ih z n ((ENNReal.add_le_add_iff_left
        (by norm_num : (1 : ℝ≥0∞) ≠ ⊤)).mp h)⟩)

end
end VFTEmulators.Gadget
