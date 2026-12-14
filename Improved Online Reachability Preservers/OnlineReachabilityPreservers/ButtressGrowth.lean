import OnlineReachabilityPreservers.ButtressResistant

/-! Grow a family of footprints at arbitrary old incidences. The
new footprint may reuse only its center's row and vertex. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Buttress
open Finset IncidenceSample Peel
variable {n p k r h w : ℕ} {half : Bool} {rows : Fin p → List (Fin n)}
  {S A : Finset (Fin p × Fin n)}

def Fresh (A e : Finset (Fin p × Fin n)) (x : Fin p × Fin n) : Prop :=
  x ∈ e ∧ (∀ y ∈ e, y.1 ∈ A.image Prod.fst → y.1 = x.1) ∧
    (∀ y ∈ e, y.2 ∈ A.image Prod.snd → y.2 = x.2)

theorem Fresh.meet {e : Finset (Fin p × Fin n)} {x : Fin p × Fin n}
    (ok : Fresh A e x) (on : x ∈ A) : A ∩ e = {x} := by
  ext y
  rw [mem_inter,mem_singleton]
  exact ⟨fun m => Prod.ext (ok.2.1 y m.2 (mem_image_of_mem _ m.1))
    (ok.2.2 y m.2 (mem_image_of_mem _ m.1)),fun eq => eq.symm ▸ And.intro on ok.1⟩

theorem attach (ok : Resistant half k r h h rows S) (pos : 0 < r)
    (part : A ⊆ S) (small : A.card ≤ h) (x) (on : x ∈ A) :
    ∃ e ∈ splitSets half k rows, e ⊆ S ∧ Fresh A e x := by
  let B := (A.image Prod.fst).erase x.1
  let D := (A.image Prod.snd).erase x.2
  have a : B.card ≤ h := (card_le_card (erase_subset ..)).trans (card_image_le.trans small)
  have b : D.card ≤ h := (card_le_card (erase_subset ..)).trans (card_image_le.trans small)
  obtain ⟨F,mem,_⟩ := ok x (part on) B D (notMem_erase _ _) (notMem_erase _ _) a b
  obtain ⟨m,sub,center⟩ := mem ⟨0,pos⟩
  have block (y) (hy : y ∈ F ⟨0,pos⟩) : y.1 ∉ B ∧ y.2 ∉ D :=
    (mem_mask.mp (mem_inter.mp (sub hy)).2).2
  exact ⟨_,liftFootprints (rows := rows) (fun _ => List.filter_sublist) m,
    sub.trans inter_subset_left,center,
    fun y hy old => Classical.byContradiction fun ne => (block y hy).1 (mem_erase.mpr ⟨ne,old⟩),
    fun y hy old => Classical.byContradiction fun ne => (block y hy).2 (mem_erase.mpr ⟨ne,old⟩)⟩

def Grow (E : Finset (Finset (Fin p × Fin n))) (S : Finset (Fin p × Fin n)) :
    ℕ → Finset (Fin p × Fin n) → Prop
  | 0, A => A ⊆ S
  | d+1, A => A ⊆ S ∧ ∀ x ∈ A, ∃ e ∈ E, Fresh A e x ∧ Grow E S d (A ∪ e)

theorem grow (ok : Resistant half k r h h rows S) (pos : 0 < r)
    (width : ∀ e ∈ splitSets half k rows, e.card ≤ w+1)
    (part : A ⊆ S) (d : ℕ) (room : A.card + w*d ≤ h+w) :
    Grow (splitSets half k rows) S d A := by
  induction d generalizing A with
  | zero => exact part
  | succ d ih =>
    rw [Nat.mul_succ] at room
    refine ⟨part,?_⟩
    intro x on
    obtain ⟨e,m,sub,fresh⟩ := attach ok pos part (by omega) x on
    have size := card_union_add_card_inter A e
    rw [fresh.meet on,card_singleton] at size
    have := width e m
    exact ⟨e,m,fresh,ih (union_subset part sub) (by omega)⟩

theorem size {E : Finset (Finset (Fin p × Fin n))} {d : ℕ}
    (growth : Grow E S d A) (non : A.Nonempty) (lower : ∀ e ∈ E, w+1 ≤ e.card) :
    A.card + w*d ≤ S.card := by
  induction d generalizing A with
  | zero => simpa using card_le_card (show A ⊆ S from growth)
  | succ d ih =>
    obtain ⟨x,on⟩ := non
    obtain ⟨e,m,fresh,next⟩ := growth.2 x on
    have step := ih next ⟨x,mem_union_left _ on⟩
    have total := card_union_add_card_inter A e
    rw [fresh.meet on,card_singleton] at total
    have := lower e m
    rw [Nat.mul_succ]
    omega

end OnlineReachabilityPreservers.Buttress
