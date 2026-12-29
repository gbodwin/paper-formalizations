import EpicFail.Executable
namespace EpicFail.Search

variable {V : Type} [LinearOrder V] [Fintype V] {E : Edges V} {w : Weight V}
  {k h f b : ℕ} {L : List (Sym2 V)} {xs : List V}

theorem scale {n k m z : ℕ} (hm : m ≤ k+1) (hz : 1 ≤ z)
    (hb : Odd.Budget n f k m b) : Odd.Budget n (z*f) k m (z*b) := by
  obtain ⟨base,a,c,d⟩ := hb
  refine ⟨base.trans (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ hz) _),?_,?_,?_⟩
  · rw [mul_pow,mul_pow,mul_left_comm]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right hz (by omega)) a
  · rw [mul_pow,mul_pow,mul_left_comm]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right hz hm) c
  · rw [mul_left_comm]; exact Nat.mul_le_mul_left _ d

omit [Fintype V] in
theorem algorithm_two (full : ∀ x, x ∈ xs) (simple : ∀ a, s(a,a) ∉ E)
    (hL : L.toFinset = E) (hn : L.Nodup) (hs : Sorted L w) (hk : 0 < k) (f : ℕ) :
    let H := build xs k f L
    H ⊆ E ∧ EFT E H w f (2*k-1) ∧ Set.InjOn (rank L) (H : Set _) ∧
      ∃ B, Double H (rank L) k B ∧ B.card ≤ (2*k-1)*f * H.card := by
  rw [build_eq]
  exact ⟨hL ▸ run_sub _ _,correct full simple hL hn hs hk f,
    (ordered_run _ hn hs).1,blocks full simple hL hn k f⟩

theorem algorithm_two_odd (full : ∀ x, x ∈ xs) (simple : ∀ a, s(a,a) ∉ E)
    (hL : L.toFinset = E) (hn : L.Nodup) (hs : Sorted L w)
    (budget : Odd.Budget (Fintype.card V) f (2*h+1) (h+1) b) :
    let H := build xs (2*h+1) f L
    H ⊆ E ∧ EFT E H w f (2*(2*h+1)-1) ∧
      H.card ≤ Odd.constant h * ((2*(2*h+1)-1)*b) := by
  obtain ⟨sub,eft,hi,B,hd,hb⟩ := algorithm_two full simple hL hn hs (by omega : 0 < 2*h+1) f
  exact ⟨sub,eft,Odd.theorem_four_two (fun a ha => simple _ (sub ha)) hi hd hb
    (scale (by omega) (by omega) budget)⟩

theorem algorithm_two_five (full : ∀ x, x ∈ xs) (simple : ∀ a, s(a,a) ∉ E)
    (hL : L.toFinset = E) (hn : L.Nodup) (hs : Sorted L w)
    (budget : Three.Budget (Fintype.card V) f b) :
    let H := build xs 3 f L
    H ⊆ E ∧ EFT E H w f 5 ∧ H.card ≤ 48*(5*b) := by
  obtain ⟨sub,eft,hi,B,hd,hb⟩ := algorithm_two full simple hL hn hs (by decide : 0 < 3) f
  refine ⟨sub,eft,Three.theorem_four_one (fun a ha => simple _ (sub ha)) hi hd hb ?_⟩
  obtain ⟨base,a,d⟩ := budget
  refine ⟨base.trans (Nat.pow_le_pow_left (by omega) _),?_,?_⟩
  · change _ * (5*f)^3 ≤ _
    rw [mul_pow,mul_pow,mul_left_comm]
    exact Nat.mul_le_mul (by decide) a
  · change _ * (5*f) ≤ _
    rw [mul_left_comm]; exact Nat.mul_le_mul_left _ d

end EpicFail.Search
