import OnlineReachabilityPreservers.StraitComparison

/-! The route packing property is genuinely stronger than a diameter
bound on admissible families. No maximality is asserted for this example. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Separator.Star
open Finset
variable {p k d : ℕ} {x y : Fin p × Fin (p+1)}

def rows (p : ℕ) : Family (p+1) p := fun i => [0,i.succ]

theorem size (p : ℕ) : mass (rows p) = p*2 := by simp [mass,rows]

theorem literal (p k : ℕ) : LiteralHalf k (rows p) := by
  refine ⟨fun i j e => by simpa [rows] using e,fun i => by simp [rows,Ne.symm (Fin.succ_ne_zero i)],?_⟩
  intro l _ b _
  have target {i : Fin p} {u v : Fin (p+1)}
      (h : SourceAudit.BeforeIn (rows p) i u v) : v = i.succ := by
    obtain ⟨hu,hv,lt⟩ := h
    simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at hu hv
    rcases hv with rfl|e
    · simp [rows] at lt
    exact e
  have last := target (b.arcStep (Fin.last l))
  rw [Fin.succ_last] at last
  exact b.river_ne_arc _ (Fin.succ_injective _ ((target b.riverStep).symm.trans last))

theorem short (hp : 0 < p) : Short (rows p) := by
  intro u hu v hv
  have center (i : Fin p) : (i,0) ∈ pieceIncidences (rows p) univ :=
    mem_pieceIncidences.mpr ⟨mem_univ _,by simp [rows]⟩
  have route : Walk (pieceIncidences (rows p) univ) 3 u v :=
    .next (.next (z := (v.1,0)) (.next (z := (u.1,0)) (.stay hu) (.inl rfl) (center u.1)) (.inr rfl) (center v.1)) (.inl rfl) hv
  apply route.extend
  have log : 1 ≤ Nat.log 2 (mass (rows p)) := by
    rw [size]
    exact Nat.le_log_of_pow_le (by decide) (by simp; omega)
  suffices h : 2 ≤ radius (mass (rows p)) by omega
  exact le_trans (show 2 ≤ 1*(2*divisor (mass (rows p))) by
    have : 0 < divisor (mass (rows p)) := by unfold divisor; positivity
    omega) (Nat.mul_le_mul_right _ log)

theorem same_path {V : Finset (Fin (p+1))} {I : Finset (Fin p)}
    (r : Route (pieceIncidences (rows p) univ) d x y V I)
    (miss : 0 ∉ V) : x.1 = y.1 := by
  induction r with
  | stay => rfl
  | @vert a b u v eq =>
    have l := (mem_pieceIncidences.mp u).2
    have m := (mem_pieceIncidences.mp v).2
    simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at l m
    simp at miss
    have ha := l.resolve_left (Ne.symm miss)
    have hb := m.resolve_left (by rw [← eq]; exact Ne.symm miss)
    exact Fin.succ_injective _ (ha.symm.trans (eq.trans hb))
  | path _ _ eq => exact eq
  | join _ _ a b =>
    simp at miss
    exact (a miss.1).trans (b miss.2)
  | back _ a => exact (a miss).symm

end OnlineReachabilityPreservers.Comparison.Separator.Star
