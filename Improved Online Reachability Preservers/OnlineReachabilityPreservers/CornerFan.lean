import OnlineReachabilityPreservers.CornerComparison

/-! At a single incidence the required number of disjoint bridges
costs only a linear factor. The bridge lengths need not agree. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Corner
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p k B r j t M : ℕ} {rows : Family n p}

def Fan (rows : Family n p) (k : ℕ) (e : Point n p) (role : Role) :
    ℕ → Finset (Fin p) → Finset (Fin n) → Prop
  | 0, _, _ => True
  | j+1, U, V => ∃ d, d+2 ≤ k ∧ ∃ b : Bridge (Before rows) d, root role b = e ∧
      Disjoint (labels b) (U.erase e.1) ∧ Disjoint (vertices b) (V.erase e.2) ∧
      Fan rows k e role j (U ∪ labels b) (V ∪ vertices b)

theorem fan {U : Finset (Fin p)} {V : Finset (Fin n)} {role : Role}
    {e : Point n p} {S : Finset (Point n p)}
    (ready : Ready rows k r S role e) (pu : U.card + j*k ≤ r) (pv : V.card + j*k ≤ r) :
    Fan rows k e role j U V := by
  induction j generalizing U V with
  | zero => exact True.intro
  | succ j ih =>
    rw [Nat.succ_mul] at pu pv
    obtain ⟨d,lim,b,_,eq,left,right⟩ := ready (U.erase e.1) (V.erase e.2)
      (by simp) (by simp) ((card_erase_le ..).trans (by omega)) ((card_erase_le ..).trans (by omega))
    rw [Fan]
    have ⟨l,v⟩ := sizes b lim
    exact ⟨d,lim,b,eq,left,right,ih
      (by have := card_union_le U (labels b);omega)
      (by have := card_union_le V (vertices b);omega)⟩

def Deficient (rows : Family n p) (k j : ℕ) (e : Point n p) : Prop :=
  ∃ role, ¬ Fan rows k e role j ∅ ∅

theorem fan_bound (ss : ∀ i, (rows i).Nodup) (full : FullMaximum n p k B)
    {T : Finset (Point n p)} (sub : T ⊆ pieceIncidences rows univ)
    (low : ∀ e ∈ T, Deficient rows k j e) : T.card ≤ price (j*k)*B := by
  have empty : core rows k (j*k) T = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e h
    obtain ⟨on,ready⟩ := core_mem.mp h
    obtain ⟨role,no⟩ := low e on
    exact no (fan (ready role) (by simp) (by simp))
  simpa only [empty,card_empty,zero_add] using prune ss full sub (j*k)

/-- A sufficient condition directly in terms of the maximizing input.
No bound on the number of bridges away from the selected set is needed. -/
theorem fan_witness (hn : 0 < n) (hp : 0 < p) (two : 2 ≤ k)
    (half : HalfMaximum n p k M) (lit : LiteralHalf k rows) (top : mass rows = M)
    {T : Finset (Point n p)} (sub : T ⊆ pieceIncidences rows univ)
    (low : ∀ e ∈ T, Deficient rows k j e) (many : mass rows ≤ t*T.card) :
    ∃ Z, Witness n p k Z ∧ Z ≤ M ∧
      M ≤ ((t*price (j*k)+1)*(18*fullFixedCutoffLoss k))*Z := by
  obtain ⟨B,full,_,_⟩ := full_exists hn hp k
  have bound := fan_bound (fun i => (lit.2.1 i).2) full sub low
  rw [top] at many
  have upper : M ≤ t*price (j*k)*B := by rw [mul_assoc];exact many.trans (Nat.mul_le_mul_left _ bound)
  obtain ⟨Z,good,cap,keep⟩ := envelope hn hp two half full
  refine ⟨Z,good,cap.trans (min_le_left ..),?_⟩
  rw [mul_assoc]
  apply le_trans _ (Nat.mul_le_mul_left _ keep)
  rcases le_total M B with a|a
  · rw [min_eq_left a];exact Nat.le_mul_of_pos_left _ (by omega)
  · rw [min_eq_right a];exact upper.trans (Nat.mul_le_mul_right _ (by omega))

end OnlineReachabilityPreservers.Comparison.Corner
