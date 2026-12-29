import SubsetFT.SlopeForce
namespace SubsetFT.Slope
open Transfer
variable {k : Nat} {H : Rel (N k)}
theorem pairs {α β : Type} {a : List α} {b : List β} (ha : a.Nodup) (hb : b.Nodup) :
    (cross a b).Nodup := by
  unfold cross List.Nodup
  apply List.pairwise_flatMap.mpr
  constructor
  · intro x _
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ hb
    exact fun h e => h (congrArg Prod.snd e)
  · apply List.Pairwise.imp _ ha
    intro x y h e he f hf eq
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp he
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hf
    exact h (congrArg Prod.fst eq)

def ids (k : Nat) := cross (cross (List.range (k*k)) (List.range k)) (List.range k)
def label (k : Nat) : (Nat × Nat) × Nat → Fin (N k) × Fin (N k)
| ((i,j),d) => (key k (.pt d (i+d*j)),key k (.pt (d+1) (i+(d+1)*j)))

theorem labels (k : Nat) : ((ids k).map (label k)).Nodup := by
  have nd : (ids k).Nodup := pairs (pairs List.nodup_range List.nodup_range) List.nodup_range
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ nd
  rintro ⟨⟨i,j⟩,d⟩ ⟨⟨x,y⟩,a⟩ h g ne e
  simp only [ids,cross_mem,List.mem_range] at h g
  have l := Code.inj (ptIn h.1.1 h.1.2 (Nat.le_of_lt h.2))
    (ptIn g.1.1 g.1.2 (Nat.le_of_lt g.2)) (congrArg Prod.fst e)
  have r := Code.inj (ptIn h.1.1 h.1.2 h.2) (ptIn g.1.1 g.1.2 g.2) (congrArg Prod.snd e)
  simp only [V.pt.injEq,Nat.succ_mul] at l r
  obtain ⟨rfl,L⟩ := l
  have : j = y := by omega
  subst y
  exact ne (by rw [Nat.add_right_cancel L])

theorem lower32 (pr : Preserves (net k) H (w k) (onePair (src k) (dst k)) (single true true)) :
    AtLeast true H (p k*k) := by
  intro L cov
  have h : ((ids k).map (label k)) ⊆ L := by
    intro a mem
    obtain ⟨⟨⟨i,j⟩,d⟩,g,rfl⟩ := List.mem_map.mp mem
    simp only [ids,cross_mem,List.mem_range] at g
    exact (cov (forced g.1.1 g.1.2 pr d g.2)).resolve_right (by simp)
  simpa only [ids,List.length_map,cross_len,List.length_range,p] using
    (labels k).length_le_of_subset h

theorem size (hk : 0 < k) : k ≤ N k ∧ N k ≤ 9*p k := by
  have a := Nat.le_mul_of_pos_right k hk
  have b := Nat.le_mul_of_pos_right (k*k) hk
  rw [count, Nat.succ_mul,Nat.mul_add k,Nat.mul_one,
    show k*(2*(k*k)) = 2*(k*k*k) by ac_rfl]
  unfold stop p
  omega

theorem simple (k : Nat) : ∀ v, ¬ net k v v := by
  have h : ∀ u v, Arc k u v → u ≠ v := by
    intro u v e
    cases e <;> simp
  exact fun _ e => h _ _ e.2.2 rfl

theorem distinct (hk : 0 < k) : src k ≠ dst k := by
  have h : 0 < p k := Nat.mul_pos (Nat.mul_pos hk hk) hk
  intro eq
  have t := Code.inj (railIn (Nat.zero_le (stop k))) (railIn (Nat.le_refl (stop k))) eq
  simp only [V.rail.injEq,stop] at t
  omega

def WeightedLinear :=
  ∃ K b : Nat, ∀ n, b ≤ n → ∀ (G : Rel n) (w : Cost n Nat), (∀ v, ¬G v v) → Positive G w →
    ∀ s t, s ≠ t → ∃ H, Preserves G H w (onePair s t) (single true true) ∧ AtMost true H (K*n)

/-- Unconditional obstruction even for loopless graphs and positive integer weights. -/
theorem not_linear : ¬WeightedLinear := by
  rintro ⟨K,b,h⟩
  let k := 9*K+b+1
  have hk : 0 < k := Nat.succ_pos _
  obtain ⟨lo,hi⟩ := size hk
  obtain ⟨_,pr,L,cov,sz⟩ := h (N k) (by exact Nat.le_trans (show b ≤ k by unfold k;omega) lo) (net k) (w k)
    (simple k) (positive k) _ _ (distinct hk)
  have l := Nat.le_trans (lower32 pr L cov) (Nat.le_trans sz (Nat.mul_le_mul_left K hi))
  rw [show K*(9*p k) = p k*(9*K) by ac_rfl] at l
  have := Nat.le_of_mul_le_mul_left l (Nat.mul_pos (Nat.mul_pos hk hk) hk)
  unfold k at this;omega
end SubsetFT.Slope
