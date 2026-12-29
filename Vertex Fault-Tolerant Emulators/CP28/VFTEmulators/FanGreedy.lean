import VFTEmulators.FanBall
namespace VFTEmulators.Gadget
open Finset N FilterFan
open scoped Classical ENNReal
noncomputable section
variable {m p : ℕ} (J : Net m) (R : Finset (Coin (N m p)))

theorem Kedge {i j : Fin m} (e : (i,j) ∈ J) : Adj (K J p) (a i) (y j) :=
  retain J _ _ (by simp [cut]) (by simp [cut]) ⟨by simp,(mem J _ _).mpr (by simp [tag,e])⟩
set_option maxHeartbeats 1200000 in
theorem Ksub (i j : Fin m) :
    K (insert (i,j) J) p ⊆ insert s(a i,y j) (K J p) := by
  intro e
  induction e using Sym2.ind with
  | _ b c =>
    intro h
    obtain ⟨h1,h2⟩ := mem_filter.mp h
    have pos := (mem _ b c).mp h1
    rw [mem_insert]
    apply or_iff_not_imp_left.mpr
    intro ne
    refine mem_filter.mpr ⟨(mem J _ _).mpr ?_,h2⟩
    cases b <;> cases c <;> simp [tag] at pos ⊢ <;>
      simp at ne <;> split_ifs at pos ⊢ <;> simp_all
theorem adjoin (far : Far J p) (i j : Fin m) (out : 5 < len (K J p) (a i) (y j)) :
    Far (insert (i,j) J) p := by
  rintro ⟨l,k⟩ h
  have sub := Ksub (p := p) J i j
  rcases mem_insert.mp h with he|he
  · cases he
    apply out.trans_le
    apply antitone
    intro e g
    exact (mem_insert.mp (sub (mem_erase.mp g).2)).resolve_left (mem_erase.mp g).1
  apply safeAdd (Kedge J he) _ (far (l,k) he) out
  intro e g
  obtain ⟨n,a⟩ := mem_erase.mp g
  exact mem_insert.mpr ((mem_insert.mp (sub a)).imp_right fun r => mem_erase.mpr ⟨n,r⟩)

def slack (f : Fin m × Fin m → Fin m) (h : ℕ) :=
  univ.filter fun i => (J.filter fun b => f b = i).card < h
theorem many {h : ℕ} (few : 2*J.card < m*h) (f : Fin m × Fin m → Fin m) :
    m < 2*(slack J f h).card := by
  have bound : (univ \ slack J f h).card*h ≤ J.card := by
    rw [← smul_eq_mul,← sum_const]
    have eq := sum_fiberwise J f (fun _ => (1 : ℕ))
    simp only [sum_const,smul_eq_mul,mul_one] at eq
    rw [← eq]
    refine le_trans ?_ (sum_le_sum_of_subset (subset_univ (univ \ slack J f h)))
    apply sum_le_sum
    intro i hi
    by_contra! bad
    exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,bad⟩)
  have e := card_sdiff_add_card univ (slack J f h)
  rw [union_eq_left.mpr (subset_univ _),card_univ,Fintype.card_fin] at e
  by_contra! q
  have g : m ≤ 2*(univ \ slack J f h).card := by omega
  exact few.not_ge ((Nat.mul_le_mul_right h g).trans (by rw [mul_assoc];exact Nat.mul_le_mul_left _ bound))

theorem addCap {h : ℕ} (f : Fin m × Fin m → Fin m)
    (cap : ∀ i, (J.filter fun b => f b = i).card ≤ h) (e : Fin m × Fin m)
    (lt : f e ∈ slack J f h) (i : Fin m) :
    ((insert e J).filter fun b => f b = i).card ≤ h := by
  rw [filter_insert]
  split_ifs with a
  · subst i;exact (card_insert_le ..).trans (mem_filter.mp lt).2
  exact cap i

end
end VFTEmulators.Gadget
