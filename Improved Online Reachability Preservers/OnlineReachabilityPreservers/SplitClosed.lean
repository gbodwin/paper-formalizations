import OnlineReachabilityPreservers.SplitPreservation

/-! Split closure in IORP. The ordinary bridge type stays unchanged. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.SplitClosed

variable {V W X I J K : Type} [LinearOrder I] [LinearOrder J] [LinearOrder K]
  {R : I → V → V → Prop} {S : J → W → W → Prop} {T : K → X → X → Prop}
  {half : Bool} {k : ℕ}

def Used (R : I → V → V → Prop) (i : I) (x : V) : Prop :=
  ∃ y, R i x y ∨ R i y x

/-- Delete incidences, partition rows into ordered subsequences, and partition
vertices into copies. Parent times are nondecreasing. Singleton rows play no
role in any bridge so we only test injectivity on endpoints of steps. -/
structure Split (R : I → V → V → Prop) (S : J → W → W → Prop) where
  row : J → I
  vertex : W → V
  tags : Monotone row
  step : ∀ {i x y}, S i x y → R (row i) (vertex x) (vertex y)
  unique : ∀ {i j x y}, Used S i x → Used S j y → row i = row j →
    vertex x = vertex y → i = j ∧ x = y

namespace Split
def refl (R : I → V → V → Prop) : Split R R :=
  ⟨id,id,monotone_id,fun h => h,fun _ _ h g => ⟨h,g⟩⟩

theorem used (f : Split R S) {i x} (h : Used S i x) : Used R (f.row i) (f.vertex x) := by
  obtain ⟨y,h⟩ := h
  exact ⟨f.vertex y,h.imp f.step f.step⟩

def comp (f : Split R S) (g : Split S T) : Split R T where
  row := f.row ∘ g.row
  vertex := f.vertex ∘ g.vertex
  tags := f.tags.comp g.tags
  step h := f.step (g.step h)
  unique h j a b := by
    obtain ⟨u,v⟩ := f.unique (g.used h) (g.used j) a b
    exact g.unique h j u v

theorem last_ne (f : Split R S) {d : ℕ} (b : Bridge S d) :
    f.row (b.arc (Fin.last d)) ≠ f.row b.river := by
  intro eq
  have h := f.unique (i := b.arc (Fin.last d)) (j := b.river)
    (x := b.vertex (Fin.last (d+1))) (y := b.vertex (Fin.last (d+1)))
    ⟨_, Or.inr (b.arcStep (Fin.last d))⟩ ⟨_,Or.inr b.riverStep⟩ eq rfl
  exact b.river_ne_arc _ h.1.symm

theorem earlier_iff (f : Split R S) {d : ℕ} (b : Bridge S d) :
    b.arc (Fin.last d) < b.river ↔ f.row (b.arc (Fin.last d)) < f.row b.river :=
  ⟨fun h => (f.tags h.le).lt_of_ne (f.last_ne b),fun h => lt_of_not_ge fun e => h.not_ge (f.tags e)⟩
end Split

def Ordinary (half : Bool) (k : ℕ) (R : I → V → V → Prop) : Prop :=
  if half then HalfBridgeFree R k else BridgeFree R k

/-- Full mode forbids every ordinary bridge in every split. Half mode
tests the final arc against the river using their original time tags,
equivalently by `Split.earlier_iff` the order of their descendant rows. -/
def Free (half : Bool) (k : ℕ) (R : I → V → V → Prop) : Prop :=
  ∀ {W J : Type} [LinearOrder J] {S : J → W → W → Prop}, Split R S → Ordinary half k S

theorem Free.ordinary (h : Free half k R) : Ordinary half k R := h (Split.refl R)

theorem Free.split (h : Free half k R) (f : Split R S) : Free half k S :=
  fun {_ _} _ {_} g => h (f.comp g)

theorem Free.halfFree (h : Free half k R) : HalfBridgeFree R k := by
  cases half
  · exact (show BridgeFree R k from h.ordinary).halfFree
  · exact h.ordinary

theorem Free.of_full (h : Free false k R) : Free half k R := by
  intro W J _ S f
  cases half
  · exact h f
  · exact (show BridgeFree S k from h f).halfFree

variable [LinearOrder V] {paths : I → Finset V}

/-- Cut immediately after the last internal river step, or later if a
river vertex intervenes. Shortening the suffix preserves the last label. -/
theorem project {d : ℕ} (f : Split (PathBefore paths) S) (b : Bridge S d) :
    ∃ j ≤ d, ∃ c : Bridge (PathBefore paths) j,
      c.river = f.row b.river ∧ c.arc (Fin.last j) = f.row (b.arc (Fin.last d)) := by
  classical
  let v := f.vertex ∘ b.vertex
  let r := f.row b.river
  let a := f.row ∘ b.arc
  have steps (i) : PathBefore paths (a i) (v i.castSucc) (v i.succ) := f.step (b.arcStep i)
  have river : PathBefore paths r (v 0) (v (Fin.last (d+1))) := f.step b.riverStep
  let A := Finset.univ.filter fun i : Fin (d+1) => v i.castSucc ∈ paths r
  obtain ⟨t,ht,maximal⟩ := Finset.exists_max_image A Fin.val
    ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,river.1⟩⟩
  let w (i : Fin (d-t.val+2)) : V := v ⟨t.val+i.val,by omega⟩
  let ix (i : Fin (d-t.val+1)) : Fin (d+1) := ⟨t.val+i.val,by omega⟩
  have different (i) : r ≠ a (ix i) := by
    intro eq
    by_cases e : ix i = Fin.last d
    · rw [e] at eq
      exact f.last_ne b eq.symm
    let j : Fin (d+1) := ⟨(ix i).val+1,by simp only [Fin.ext_iff,Fin.val_last] at e; omega⟩
    have h : v j.castSucc ∈ paths r := eq.symm ▸ (steps (ix i)).2.1
    have bound := maximal j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    simp only [j,ix] at bound
    omega
  have order : StrictMono v := Fin.strictMono_iff_lt_succ.mpr fun i => (steps i).2.2
  have endEq : w (Fin.last (d-t.val+1)) = v (Fin.last (d+1)) := by
    apply congrArg v
    apply Fin.ext
    simp only [Fin.val_last]
    omega
  have edge : PathBefore paths r (w 0) (w (Fin.last (d-t.val+1))) := by
    rw [endEq]
    exact ⟨(Finset.mem_filter.mp ht).2,river.2.1,order (show t.castSucc < Fin.last (d+1) from t.isLt)⟩
  obtain ⟨j,hj,c,hr,ha⟩ := OrderedDetour.shorten_indexed w (a ∘ ix) r different edge
    (fun i => steps (ix i))
  have last : ix (Fin.last (d-t.val)) = Fin.last d := by
    apply Fin.ext
    simp only [ix,Fin.val_last]
    omega
  exact ⟨j,by omega,c,hr,ha.trans (congrArg a last)⟩

/-- Common vertex order makes both versions of exclusion equivalent at
every cutoff, even allowing nonconsecutive pieces and vertex copies. -/
theorem common_iff :
    Free half k (PathBefore paths) ↔ Ordinary half k (PathBefore paths) := by
  refine ⟨Free.ordinary, fun h => ?_⟩
  intro W J _ S f
  cases half
  · intro d short
    refine ⟨fun b => ?_⟩
    obtain ⟨j,hj,c,_,_⟩ := project f b
    exact (h (show j+2 ≤ k by omega)).false c
  · intro d short b early
    obtain ⟨j,hj,c,hr,ha⟩ := project f b
    apply h (by omega) c
    rw [ha,hr]
    exact (f.earlier_iff b).mp early

end OnlineReachabilityPreservers.SplitClosed
