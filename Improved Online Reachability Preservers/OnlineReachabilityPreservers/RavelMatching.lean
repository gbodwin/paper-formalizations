import OnlineReachabilityPreservers.RavelRelay

/-! Charge only sets of successive returns with different first
landings and different final blocks. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Ravel
open Finset
open scoped Classical
variable {n p L : ℕ} {rows : Fin p → List (Fin n)} {i : Fin p} {x : Fin n}

def destination (rows : Fin p → List (Fin n)) (L : ℕ) (i : Fin p) (a : Fin n × Fin n) :=
  (rows i).idxOf a.2 / L

structure Matching (rows : Fin p → List (Fin n)) (L : ℕ) (i : Fin p) (x : Fin n)
    (s : Finset (Fin n × Fin n)) : Prop where
  via : ∀ a ∈ s, Via rows i x a.1 a.2
  left : Set.InjOn (fun a : Fin n × Fin n => a.1) ↑s
  right : Set.InjOn (destination rows L i) ↑s

noncomputable def width (rows : Fin p → List (Fin n)) (L : ℕ) (i : Fin p) (x : Fin n) :=
  (univ.filter (Matching rows L i x)).sup card

noncomputable def load (rows : Fin p → List (Fin n)) (L : ℕ) :=
  ∑ a ∈ pieceIncidences rows univ, width rows L a.1 a.2

theorem le_width {s} (match' : Matching rows L i x s) : s.card ≤ width rows L i x :=
  le_sup (f := card) (mem_filter.mpr ⟨mem_univ _,match'⟩)

theorem width_le {b : ℕ} (limit : ∀ s, Matching rows L i x s → s.card ≤ b) :
    width rows L i x ≤ b := by
  apply Finset.sup_le
  exact fun s hs => limit s (mem_filter.mp hs).2

theorem width_le_relay : width rows L i x ≤ (relay rows L i x).card := by
  apply width_le
  intro s match'
  rw [← card_image_of_injOn match'.right]
  apply card_le_card
  intro a ha
  obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
  exact mem_relay_of_via (match'.via _ hz)

theorem load_le_budget : load rows L ≤ budget rows L := sum_le_sum fun _ _ => width_le_relay

/-- A choice of first landings and destination blocks jointly meeting
the pairs bounds the matching number, even with unbounded multiplicities. -/
theorem cover (a : Finset (Fin n)) (b : Finset ℕ)
    (hit : ∀ y t, Via rows i x y t → y ∈ a ∨ (rows i).idxOf t/L ∈ b) :
    width rows L i x ≤ a.card + b.card := by
  apply width_le
  intro s m
  let u := s.filter fun z => z.1 ∈ a
  have first : u.card ≤ a.card := by
    have inj : Set.InjOn (fun z : Fin n × Fin n => z.1) ↑u := m.left.mono fun _ h => (mem_filter.mp h).1
    rw [← card_image_of_injOn inj]
    apply card_le_card
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp hz).2
  have last : (s \ u).card ≤ b.card := by
    have inj : Set.InjOn (destination rows L i) ↑(s \ u) := m.right.mono fun _ h => (mem_sdiff.mp h).1
    rw [← card_image_of_injOn inj]
    apply card_le_card
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    obtain ⟨hs,hne⟩ := mem_sdiff.mp hz
    exact (hit _ _ (m.via _ hs)).resolve_left fun h => hne (mem_filter.mpr ⟨hs,h⟩)
  have := card_sdiff_add_card_eq_card (show u ⊆ s from fun _ h => (mem_filter.mp h).1)
  omega

end OnlineReachabilityPreservers.Ravel
