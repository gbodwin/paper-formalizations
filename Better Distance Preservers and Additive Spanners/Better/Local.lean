import Better.Tree
namespace Better.Balls
open Finset
universe u

/-- Conjecture 11 in cubes. K must be uniform across all finite graphs. -/
def Conjecture (K : ℕ) : Prop :=
  ∀ {W : Type u} [Fintype W] (G : SimpleGraph W) (P : Finset (W × W)),
    ∃ H : SimpleGraph W, H ≤ G ∧ (∀ p ∈ P, H.edist p.1 p.2 = G.edist p.1 p.2) ∧
      H.edgeSet.ncard^3 ≤ K^3*((Fintype.card W)^3+(Fintype.card W)^2*P.card^2)

/-- Exact local preservation budget sufficient for a fixed density E. -/
def Budget (K E b : ℕ) : Prop :=
  ∀ {W : Type u} [Fintype W] (G : SimpleGraph W) (P : Finset (W × W)),
    P.card^2 ≤ Fintype.card W * E^3 → P.card ≤ b^2*E^2 →
    ∃ H : SimpleGraph W, H ≤ G ∧ (∀ p ∈ P, H.edist p.1 p.2 = G.edist p.1 p.2) ∧
      H.edgeSet.ncard ≤ K*E*Fintype.card W

/-- Local demand budget at the independent layer scale Q. -/
def Batch (K E b Q : ℕ) : Prop :=
  ∀ {W : Type u} [Fintype W] (G : SimpleGraph W) (P : Finset (W × W)),
    P.card^2*b^3 ≤ Fintype.card W * Q^3 → P.card ≤ Q^2 → P.card*b^3 ≤ 8*Fintype.card W*Q →
    ∃ H : SimpleGraph W, H ≤ G ∧ (∀ p ∈ P, H.edist p.1 p.2 = G.edist p.1 p.2) ∧
      H.edgeSet.ncard ≤ K*E*Fintype.card W

theorem toBatch {K E b : ℕ} (hb : 0 < b) (bd : Budget.{u} K E b) :
    Batch.{u} K E b (b*E) := by
  intro W inst G P hp cap _
  apply bd G P _ (by rwa [mul_pow] at cap)
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hb 3)
  exact hp.trans (by ring_nf; exact le_rfl)

/-- Theorem 15 [BW16] as an explicit external premise. F bounds the
polylogarithmic factor for inputs of size up to N. -/
def Internal (N K F E : ℕ) : Prop :=
  ∀ {W : Type u} [Fintype W] (G : SimpleGraph W), Fintype.card W ≤ N →
    ∃ (H : SimpleGraph W) (err : ℕ), Spans G H err ∧ H.edgeSet.ncard ≤ K*E*Fintype.card W ∧
      err^2*E ≤ F^2*Fintype.card W

theorem budget_of_conjecture {K E b : ℕ} (c : Conjecture.{u} K) (he : 0 < E) :
    Budget.{u} (2*K) E b := by
  intro W inst G P hp _
  obtain ⟨H,sub,hp',bound⟩ := c G P
  refine ⟨H,sub,hp',?_⟩
  apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
  apply bound.trans
  let n := Fintype.card W
  have lo : n^3 ≤ n^3*E^3 := Nat.le_mul_of_pos_right _ (pow_pos he _)
  have hi : n^2*P.card^2 ≤ n^3*E^3 := by
    exact (Nat.mul_le_mul_left (n^2) hp).trans (by ring_nf; exact le_rfl)
  calc
    _ ≤ K^3*(n^3*E^3+n^3*E^3) := Nat.mul_le_mul_left _ (Nat.add_le_add lo hi)
    _ = 2*(K*E*n)^3 := by ring
    _ ≤ 8*(K*E*n)^3 := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by unfold n; ring

variable {V : Type u} [Fintype V] {G H : SimpleGraph V} {c : V} {r E K F b : ℕ}

theorem bottleneck_local {Q : ℕ} (hb : 0 < b) (bd : Batch.{u} K E b Q)
    (small : (ball G c r).card ≤ b^3*Q)
    (thin : (layer G c r).card^2*b^3 ≤ (ball G c r).card*Q) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.edgeSet.ncard ≤ K*E*(ball G c r).card ∧
      LayerExact G H c r := by
  classical
  let S := ball G c r
  let A := S.attach.filter (fun v => v.val ∈ layer G c r)
  have cnt : A.card ≤ (layer G c r).card :=
    card_le_card_of_injOn Subtype.val (fun _ h => (mem_filter.mp h).2)
      (fun _ _ _ _ h => Subtype.ext h)
  have lin : (A ×ˢ A).card*b^3 ≤ Fintype.card ↥S * Q := by
    rw [card_product,Fintype.card_coe,← sq]
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left cnt 2)).trans thin
  have limit : (A ×ˢ A).card ≤ Q^2 := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hb 3)
    apply lin.trans
    rw [Fintype.card_coe]
    exact (Nat.mul_le_mul_right _ small).trans (by ring_nf; exact le_rfl)
  have cap : (A ×ˢ A).card^2*b^3 ≤ Fintype.card ↥S * Q^3 := by
    convert Nat.mul_le_mul lin limit using 1 <;> ring
  obtain ⟨J,sub,jp,jc⟩ := bd (W := ↥S) (G.induce (S : Set V)) (A ×ˢ A) cap limit
    (lin.trans (Nat.mul_le_mul_right _ (by omega)))
  obtain ⟨H,le,cost,dist⟩ := lift_graph G S sub
  rw [Fintype.card_coe] at jc
  refine ⟨H,le,cost.trans jc,?_⟩
  intro x y hx hy
  have h : (x,y) ∈ A ×ˢ A := mem_product.mpr ⟨mem_filter.mpr ⟨mem_attach _ _,hx⟩,
    mem_filter.mpr ⟨mem_attach _ _,hy⟩⟩
  exact (dist x y).trans (jp _ h).le

/-- All ordered pairs in the induced ball are approximated, even though
only geodesics wholly contained in that ball will be charged. -/
def Local (G H : SimpleGraph V) (S : Finset V) (err : ℕ) :=
  ∀ u v : ↥S, H.edist u.val v.val ≤ (G.induce (S : Set V)).edist u v + err

theorem large_local (inner : Internal.{u} (Fintype.card V) K F E)
    (G : SimpleGraph V) (S : Finset V) :
    ∃ (H : SimpleGraph V) (err : ℕ), H ≤ G ∧ H.edgeSet.ncard ≤ K*E*S.card ∧
      err^2*E ≤ F^2*S.card ∧ Local G H S err := by
  obtain ⟨J,err,⟨sub,jp⟩,jc,je⟩ :=
    inner (W := ↥S) (G.induce (S : Set V)) (by rw [Fintype.card_coe]; exact card_le_univ _)
  obtain ⟨H,le,cost,dist⟩ := lift_graph G S sub
  rw [Fintype.card_coe] at jc je
  exact ⟨H,err,le,cost.trans jc,je,fun u v => (dist u v).trans (jp u v)⟩

theorem Local.segment {S : Finset V} {err n : ℕ} {x y : V}
    (localBound : Local G H S err) (w : Walk (arcs G) x y n)
    (inside : ∀ j, j ≤ n → w.atV j ∈ S) :
    H.edist x y ≤ ↑(n+err) := by
  have a : x ∈ S := by simpa only [w.first] using inside 0 (by omega)
  have b : y ∈ S := by simpa only [w.last] using inside n le_rfl
  rw [Nat.cast_add]
  exact (localBound ⟨x,a⟩ ⟨y,b⟩).trans (add_le_add (induced_length w S inside a b) le_rfl)

end Better.Balls
