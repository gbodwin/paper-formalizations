import OnlineReachabilityPreservers.WindowStripSlots

/-! The concrete list family excluding full bridges through six. -/
set_option autoImplicit false
noncomputable section
namespace OnlineReachabilityPreservers.WindowStrip.Layout
open scoped Classical
variable {N d : ℕ} [NeZero d] [Nontrivial (ZMod d)]
local notation "Before" => SourceAudit.BeforeIn

theorem ofFn_rank {V : Type*} [DecidableEq V] {m : ℕ} {f : Fin m → V}
    (inj : Function.Injective f) (i : Fin m) : (List.ofFn f).idxOf (f i) = i.val := by
  have on : f i ∈ List.ofFn f := List.mem_ofFn.mpr ⟨_,rfl⟩
  have e := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr on)
  rw [List.getElem_ofFn] at e
  exact congrArg Fin.val (inj e)

theorem ofFn_step {V : Type*} [DecidableEq V] {m : ℕ} {f : Fin m → V}
    (inj : Function.Injective f) {x y : V} (hx : x ∈ List.ofFn f) (hy : y ∈ List.ofFn f)
    (lt : (List.ofFn f).idxOf x < (List.ofFn f).idxOf y) :
    ∃ i j, i < j ∧ x = f i ∧ y = f j := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hy
  rw [ofFn_rank inj,ofFn_rank inj] at lt
  exact ⟨i,j,lt,rfl,rfl⟩

theorem before_main (g : Copy N d) (i j : Fin (N+1)) (lt : i < j) :
    Before rows (.inl g) (mainAt g i) (mainAt g j) := by
  refine ⟨main_mem ..,main_mem ..,?_⟩
  rw [rows,ofFn_rank (main_injective g),ofFn_rank (main_injective g)]
  exact lt

theorem before_support (e : Support N d) {x y : Vtx N d}
    (hx : x ∈ rows (.inr e)) (hy : y ∈ rows (.inr e)) (lt : value e.1 y < value e.1 x) :
    Before rows (.inr e) x y := by
  refine ⟨hx,hy,?_⟩
  rw [rows] at hx hy ⊢
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hy
  rw [ofFn_rank (support_injective e),ofFn_rank (support_injective e)]
  exact (ranked e).lt_iff_gt.mp lt

theorem aux_step (j : Edge N) (g : Copy N d) :
    Before rows (.inr (line j g)) (mark (side j true) g) (mark (side j false) g) := by
  apply before_support
  · rw [← endpoint_entry j true g]
    exact end_mem ..
  · rw [← endpoint_entry j false g]
    exact end_mem ..
  change value j _ < value j _
  rw [value_mark,value_mark]
  exact sub_pos.mp (gap_pos ..)

theorem as_step (i : Row N d) (x y : Vtx N d) (h : Before rows i x y) : Step i x y := by
  obtain ⟨a,b,c⟩ := h
  cases i with
  | inl g =>
    obtain ⟨l,r,lt,rfl,rfl⟩ := ofFn_step (main_injective g) a b c
    exact .main _ _ _ lt
  | inr e =>
    obtain ⟨l,r,lt,rfl,rfl⟩ := ofFn_step (support_injective e) a b c
    exact .aux _ _ _ _ _ (via_line ..) (via_line ..) (ranked e lt)

theorem lists_full (N d : ℕ) [NeZero d] [Nontrivial (ZMod d)] :
    BridgeFree (Before (@rows N d _ _)) 6 := by
  intro k hk
  exact ⟨fun b => (bridgeFree N d hk).false (b.mapPaths id Function.injective_id as_step)⟩

end OnlineReachabilityPreservers.WindowStrip.Layout
