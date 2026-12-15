import OnlineReachabilityPreservers.ZoneFrostEncode

/-! Small degrees use one code for each possible height. For the other degrees the same price controls both the number of choices and the capacity reserved for each one. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.RankMesh
open WindowPair Finset
variable {p q T L G : ℕ} {s u : Finset (Fin p)} {a : Fin q → Fin p → ℕ} {b : Fin p → ℕ}
open RankSchedule (height)
abbrev Code (q T : ℕ) := Fin (pad q T) ⊕ LongCode q T
def K (q : ℕ) := (q+1)*2^q + RankPrefix.budget q (factor q) * (q+1)
def index (c : Code q T) : ℕ := Sum.elim (fun i => i.val+1) level c
def capacity (c : Code q T) (L : ℕ) := L*2^(index c)
def fee (s : Finset (Fin p)) (L : ℕ) (c : Code q T) : ℕ :=
  Sum.elim (fun i => if height s L = i.val then s.card+L else 0)
    (fun _ => s.card / 2^span q T) c

theorem count (hq : 0 < q) (ht : 0 < T) :
    Fintype.card (Code q T) ≤ K q * power q T := by
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_prod,Fintype.card_fin,K,add_mul]
  refine Nat.add_le_add ?_ ((Nat.mul_le_mul_right _ (RankPrefix.count (by
    unfold factor;positivity : 0 < factor q*T))).trans_eq ?_)
  · have big := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ q from hq)
    have le : T ≤ power q T := by
      simpa [power] using Nat.pow_le_pow_right ht (show 1 ≤ 2^q-1 by omega)
    unfold pad span
    rw [← mul_assoc]
    exact Nat.mul_le_mul_left _ le
  unfold RankPrefix.budget power
  rw [mul_pow (factor q)]
  ring

theorem total (s : Finset (Fin p)) (L : ℕ) (hq : 0 < q) (ht : 0 < T) :
    (∑ c : Code q T, fee s L c) ≤ (s.card+L) + K q*s.card := by
  rw [Fintype.sum_sum_type]
  refine Nat.add_le_add ?_ ?_
  · simp only [fee,Sum.elim_inl]
    by_cases small : height s L < pad q T
    · let j : Fin (pad q T) := ⟨height s L,small⟩
      rw [sum_eq_single j]
      · simp [j]
      · exact fun i _ ne => ite_eq_right fun eq => ne (Fin.ext eq.symm)
      simp
    have no (i : Fin (pad q T)) : height s L ≠ i.val := fun e => small (e.symm ▸ i.isLt)
    simp [no]
  simp only [fee,Sum.elim_inr,sum_const,card_univ,smul_eq_mul]
  have bound : Fintype.card (LongCode q T) ≤ K q * 2^span q T := by
    have num := count hq ht
    rw [Fintype.card_sum] at num
    exact le_trans (by omega : Fintype.card (LongCode q T) ≤ K q*power q T)
      (Nat.mul_le_mul_left _ (shield q T))
  exact (Nat.mul_le_mul_right _ bound).trans (by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_div_le ..))

noncomputable def group (s : Finset (Fin p)) (a : Fin q → Fin p → ℕ) (b : Fin p → ℕ) (L : ℕ)
    (c : Code q T) : Finset (Fin p) := by
  classical
  exact Sum.elim (fun i => if height s L = i.val then s else ∅)
    (fun c => s.filter (Fits s a b L c)) c

theorem cover (ht : 0 < T) (top : ∀ i, b i ≤ rank s i)
    (small : s.card/L < 2^(T^(2^q))) :
    s.card ≤ ∑ c : Code q T, (group s a b L c).card := by
  classical
  refine le_trans (card_le_card ?_) (card_biUnion_le (s:=univ) (t:=group s a b L (T:=T)))
  intro i hi
  by_cases lo : height s L < pad q T
  · exact mem_biUnion.mpr ⟨.inl ⟨height s L,lo⟩,mem_univ _,by simpa [group] using hi⟩
  obtain ⟨c,hc⟩ := encode (a:=a) ht top small (le_of_not_gt lo) i
  exact mem_biUnion.mpr ⟨.inr c,mem_univ _,mem_filter.mpr ⟨hi,hc⟩⟩

end OnlineReachabilityPreservers.RankMesh
