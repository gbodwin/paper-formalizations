import OnlineReachabilityPreservers.SplitClosed
import OnlineReachabilityPreservers.DistinctEnvelopeUpdate

/-! A split-only prior suffices in the two exponent updates.
Project both sides of a short incidence cycle after intersection pruning. -/
namespace OnlineReachabilityPreservers.SplitClosed
variable {I J W V : Type}
private def bridgeSlots {S : J → W → W → Prop} {k : ℕ} (b : Bridge S k) : Fin (k+2) → J :=
  Fin.snoc b.arc b.river

private theorem bridgeSlots_injective {S : J → W → W → Prop} {k : ℕ} (b : Bridge S k) :
    Function.Injective (bridgeSlots b) := by
  intro a c eq
  refine Fin.lastCases (motive := fun a => bridgeSlots b a = bridgeSlots b c → a = c) ?_ ?_ a eq
  · intro eq
    refine Fin.lastCases (motive := fun c => bridgeSlots b (Fin.last (k+1)) = bridgeSlots b c → _ = c) ?_ ?_ c eq
    · exact fun _ => rfl
    · intro d equal
      exact (b.river_ne_arc d (by simpa only [bridgeSlots, Fin.snoc_last, Fin.snoc_castSucc] using equal)).elim
  · intro d eq
    refine Fin.lastCases (motive := fun c => bridgeSlots b d.castSucc = bridgeSlots b c → d.castSucc = c) ?_ ?_ c eq
    · intro equal
      exact (b.river_ne_arc d (by simpa only [bridgeSlots, Fin.snoc_last, Fin.snoc_castSucc] using equal.symm)).elim
    · intro e equal
      exact congrArg Fin.castSucc (b.distinctArcs (by simpa only [bridgeSlots, Fin.snoc_castSucc] using equal))

private theorem cycleNext_castSucc {k : ℕ} (i : Fin (k+1)) :
    (i.castSucc : Fin (k+2)) + 1 = i.succ := by
  apply Fin.ext
  rw [Fin.val_add, Fin.val_one, Fin.val_castSucc, Fin.val_succ]
  exact Nat.mod_eq_of_lt (Nat.succ_lt_succ i.isLt)

private theorem cycleNext_last (k : ℕ) : (Fin.last (k+1) : Fin (k+2)) + 1 = 0 := by
  apply Fin.ext
  rw [Fin.val_add, Fin.val_one, Fin.val_last, Fin.val_zero]
  exact Nat.mod_self _

private theorem cycleNext_ne {k : ℕ} (i : Fin (k+2)) : i ≠ i+1 := by
  refine Fin.lastCases (motive := fun i : Fin (k+2) => i ≠ i+1) ?_ ?_ i
  · rw [cycleNext_last]
    exact fun h => by have zero := congrArg Fin.val h; simp at zero
  · intro j
    rw [cycleNext_castSucc]
    exact fun h => by have equal := congrArg Fin.val h; simp at equal

private theorem cyclicNear {k : ℕ} (short : k ≤ 3) {i j : Fin (k+2)} (different : i ≠ j) :
    j = i+1 ∨ i = j+1 ∨ j = (i+1)+1 ∨ i = (j+1)+1 := by
  interval_cases k <;> fin_cases i <;> fin_cases j <;> first | contradiction | decide

private theorem short_injective {A : Type} {k : ℕ} (short : k ≤ 3)
    (a : Fin (k+2) → A) (adj : ∀ i, a i ≠ a (i+1))
    (apart : ∀ i, a i ≠ a (i+1+1)) : Function.Injective a := by
  intro i j eq
  by_contra different
  rcases cyclicNear short different with rfl | rfl | rfl | rfl
  · exact adj i eq
  · exact adj j eq.symm
  · exact apart i eq
  · exact apart j eq.symm

variable [LinearOrder I] [LinearOrder J] [DecidableEq V]
local notation "Before" => SourceAudit.BeforeIn

private theorem lift_short {paths : I → List V}
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j → y ∈ paths i → y ∈ paths j → x = y)
    {S : J → W → W → Prop} (f : Split (Before paths) S)
    {k : ℕ} (hi : k ≤ 3) (b : Bridge S k) :
    ∃ c : Bridge (Before paths) k, c.arc = f.row ∘ b.arc ∧ c.river = f.row b.river := by
  let slot := bridgeSlots b
  let a := f.row ∘ slot
  let x := f.vertex ∘ b.vertex
  have ends (i : Fin (k+2)) :
      Used S (slot i) (b.vertex i) ∧ Used S (slot i) (b.vertex (i+1)) := by
    refine Fin.lastCases (motive := fun i => Used S (slot i) (b.vertex i) ∧
      Used S (slot i) (b.vertex (i+1))) ?_ ?_ i
    · simp only [slot,bridgeSlots,Fin.snoc_last,cycleNext_last]
      exact ⟨⟨_,Or.inr b.riverStep⟩,⟨_,Or.inl b.riverStep⟩⟩
    intro j
    rw [cycleNext_castSucc]
    simp only [slot,bridgeSlots,Fin.snoc_castSucc]
    exact ⟨⟨_,Or.inl (b.arcStep j)⟩,⟨_,Or.inr (b.arcStep j)⟩⟩
  have mem {j v} (h : Used S j v) : f.vertex v ∈ paths (f.row j) := by
    obtain ⟨_,h|h⟩ := f.used h
    · exact h.1
    · exact h.2.1
  have l (i) : x i ∈ paths (a i) := mem (ends i).1
  have r (i) : x (i+1) ∈ paths (a i) := mem (ends i).2
  have adj (i) : a i ≠ a (i+1) := fun e => cycleNext_ne i (bridgeSlots_injective b
    (f.unique (ends i).2 (ends (i+1)).1 e rfl).1)
  have next (i) : x i ≠ x (i+1) := fun e => cycleNext_ne i (b.distinctVertices
    (f.unique (ends i).1 (ends i).2 rfl e).2)
  have injA : Function.Injective a := by
    apply short_injective hi a adj
    intro i same
    exact next (i+1) (unique (adj i) (r i) (l (i+1)) (same.symm ▸ l (i+1+1)) (r (i+1)))
  have injX : Function.Injective x := by
    apply short_injective hi x next
    intro i same
    exact next i (unique (adj i) (l i) (same.symm ▸ r (i+1)) (r i) (l (i+1)))
  refine ⟨⟨x,f.row ∘ b.arc,f.row b.river,injX,?_,?_,f.step b.riverStep,
    fun i => f.step (b.arcStep i)⟩,rfl,rfl⟩
  · intro i j eq
    apply Fin.castSucc_injective
    apply injA
    simpa only [a,slot,bridgeSlots,Function.comp_apply,Fin.snoc_castSucc] using eq
  · intro i eq
    have absurd : Fin.last (k+1) = i.castSucc := injA (by
      simpa only [a,slot,bridgeSlots,Function.comp_apply,Fin.snoc_castSucc,Fin.snoc_last] using eq)
    exact Fin.castSucc_ne_last i absurd.symm

theorem linear_free {paths : I → List V}
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j → y ∈ paths i → y ∈ paths j → x = y)
    {mode : Bool} {size : ℕ} (small : size ≤ 5) (legal : Ordinary mode size (Before paths)) :
    Free mode size (Before paths) := by
  intro W J _ S f
  have lift {k : ℕ} (bound : k+2 ≤ size) (b : Bridge S k) :
      ∃ c : Bridge (Before paths) k, c.arc = f.row ∘ b.arc ∧ c.river = f.row b.river := by
    cases k with
    | zero =>
      refine ⟨⟨f.vertex ∘ b.vertex,f.row ∘ b.arc,f.row b.river,?_,fun i j _ => Fin.ext (by omega),
        ?_,f.step b.riverStep,fun i => f.step (b.arcStep i)⟩,rfl,rfl⟩
      · intro i j eq
        have diff : f.vertex (b.vertex 0) ≠ f.vertex (b.vertex 1) := listBefore_ne (f.step b.riverStep)
        fin_cases i <;> fin_cases j <;> first | rfl | exact (diff eq).elim | exact (diff eq.symm).elim
      · intro i
        rw [show i = Fin.last 0 from Fin.ext (by simp)]
        exact (f.last_ne b).symm
    | succ k => exact lift_short unique f (by omega) b
  cases mode
  · intro k hk
    constructor
    intro b
    obtain ⟨c,_,_⟩ := lift hk b
    exact ((show BridgeFree (Before paths) size from legal) hk).false c
  · intro k hk b early
    obtain ⟨c,arc,river⟩ := lift hk b
    apply (show HalfBridgeFree (Before paths) size from legal) hk c
    rw [arc,river]
    exact (f.earlier_iff b).mp early

open Finset

/-- Only a prior for split-closed, distinct, nonempty rows is needed. -/
def Prior (mode : Bool) (rate : ℝ → ℝ → ℝ) : Prop :=
  ∃ C ≥ 1, ∀ (n p : ℕ) (rows : Fin p → List (Fin n)), Function.Injective rows →
    (∀ i, rows i ≠ []) → (∀ i, (rows i).Nodup) → Free mode 4 (Before rows) →
    (∑ i, ((rows i).length : ℝ)) ≤ C * rate n p

theorem Prior.ordinary {mode : Bool} {rate : ℝ → ℝ → ℝ}
    (prior : Prior mode rate)
    (mono : ∀ (n q p : ℕ), q ≤ p → rate n q ≤ rate n p)
    (linear : ∀ (n p : ℕ), (p : ℝ) ≤ rate n p) :
    DistinctFourEnvelope mode rate := by
  obtain ⟨C,hC,input⟩ := prior
  refine ⟨2*(C+1),by linarith,?_⟩
  intro n p original _ _ si legal
  have half : HalfBridgeFree (Before original) 4 := by
    cases mode
    · exact (show BridgeFree (Before original) 4 from legal).halfFree
    · exact legal
  obtain ⟨paths,sub,unique,part,full,mass⟩ := prune_ordered_indices si (by decide) half
  have closed : Free mode 4 (Before paths) := by
    apply linear_free unique (by decide)
    cases mode
    · exact full legal
    · exact part
  classical
  let long := (univ : Finset (Fin p)).filter fun i => 2 ≤ (paths i).length
  let order : Fin long.card ≃o long := Fintype.orderIsoFinOfCardEq long (Fintype.card_coe long)
  let label (i : Fin long.card) : Fin p := (order i).val
  let kept (i : Fin long.card) : List (Fin n) := paths (label i)
  have arrives : StrictMono label := fun _ _ earlier => order.strictMono earlier
  have length (i : Fin long.card) : 2 ≤ (kept i).length := (mem_filter.mp (order i).property).2
  have allowed : Free mode 4 (Before kept) := closed.split
    ⟨label,id,arrives.monotone,fun {_ _ _} h => h,fun _ _ h e => ⟨arrives.injective h,e⟩⟩
  have simple (i) : (kept i).Nodup := (sub (label i)).nodup (si _)
  have different := nontrivial_halfFree_paths_injective simple length (by decide : 2 ≤ 4) allowed.halfFree
  have bound := input n long.card kept different
    (fun i => List.length_pos_iff.mp (by have := length i; omega)) simple allowed
  have hq : long.card ≤ p := by simpa only [card_univ,Fintype.card_fin] using card_le_univ long
  have size : (∑ i, (paths i).length) ≤ (∑ i, (kept i).length)+p := by
    have keptMass : (∑ i, (kept i).length) = ∑ i ∈ long, (paths i).length :=
      (Equiv.sum_comp order.toEquiv (fun i : long => (paths i).length)).trans
        (long.sum_coe_sort (fun i => (paths i).length))
    have remainder : (∑ i ∈ longᶜ, (paths i).length) ≤ p := by
      calc
        _ ≤ ∑ _i ∈ longᶜ, 1 := sum_le_sum fun i hi => by
          have outside : i ∉ long := mem_compl.mp hi
          have short : ¬ 2 ≤ (paths i).length := fun bound => outside (mem_filter.mpr ⟨mem_univ _,bound⟩)
          omega
        _ = (longᶜ : Finset (Fin p)).card := by simp
        _ ≤ p := by simpa only [card_univ, Fintype.card_fin] using card_le_univ (longᶜ : Finset (Fin p))
    rw [keptMass, ← sum_add_sum_compl long (fun i => (paths i).length)]
    exact Nat.add_le_add_left remainder _
  rw [mul_assoc]
  apply mass.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [add_mul,one_mul]
  have cast : (∑ i, ((paths i).length : ℝ)) ≤ (∑ i, ((kept i).length : ℝ)) + (p:ℝ) := by
    exact_mod_cast size
  exact cast.trans (add_le_add (bound.trans (mul_le_mul_of_nonneg_left
    (mono n long.card p hq) (by linarith))) (linear n p))

theorem lemma37_split {a b : ℝ} (ha : 8/11 - 1/1000 ≤ a) (ha' : a < 3/4)
    (hb : 2/3 ≤ b) (hb' : b ≤ 701/1000) (prior : Prior true (onlineRate a b)) :
    HalfFourEnvelope.{0,0} ((2+b)/(3+b)) (onlineExponentStep b) := by
  apply lemma37_from_distinct ha ha' hb hb'
  apply prior.ordinary
  · intro n q p le
    exact onlineRate_mono (by linarith) (by linarith) (by linarith) (by linarith)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) le_rfl (Nat.cast_le.mpr le)
  · exact fun _ _ => (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem lemma42_split {b : ℝ} (lo : 2/3 ≤ b) (hi : b ≤ 3/4)
    (prior : Prior false (offlineRate b)) :
    FullFourEnvelope.{0,0} (offlineExponentStep b) := by
  apply lemma42_from_distinct lo hi
  apply prior.ordinary
  · intro n q p le
    exact offlineRate_mono (by linarith) (by linarith)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) le_rfl (Nat.cast_le.mpr le)
  · exact fun _ _ => (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

end OnlineReachabilityPreservers.SplitClosed
