import OnlineReachabilityPreservers.ReturnCorridorLabels

/-! Two arbitrary short routes can share both exterior and interior labels.
Only the labels on each individual route have to be distinct. The sampling
cuts replace both routes before invoking full exclusion on the input. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Corridor
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [DecidableEq V] {h k : ℕ}

/-- The exterior consists of the river R and its two outside segments A and B.
The two routes away from u and into z may share labels with each other,
with R, and with either of A and B. -/
def Separated (kept : I → List V) (h k : ℕ) : Prop :=
  ∀ ⦃R P a b u z s t A B X Y⦄, Before kept R a b →
    Route kept a u A → Route kept z b B → (R :: (A ++ P :: B)).Nodup →
    u ∈ kept P → z ∈ kept P → s ∈ kept P → t ∈ kept P →
    Route kept u s X → X.Nodup → P ∉ X → X.length ≤ h →
    Route kept t z Y → Y.Nodup → P ∉ Y → Y.length ≤ h →
    A.length+B.length+2*h+2 ≤ k → Before kept P t s

/-- Keep at least one part in (4h)² with universal separation at radius h. -/
theorem separate [Fintype I] [Fintype V] (rows : I → List V)
    (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) k) (pos : 0 < h) :
    ∃ kept : I → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      (∑ i, (rows i).length) ≤ (4*h)^2 * ∑ i, (kept i).length ∧ Separated kept h k := by
  obtain ⟨mid,sub,mass,outgoing⟩ := sample rows ss pos true (fun i x => (rows i).idxOf x)
  have simple (i) := (sub i).nodup (ss i)
  obtain ⟨kept,keep,gain,incoming⟩ := sample mid simple pos false
    (fun i x => (rows i).length - (rows i).idxOf x)
  have small (i) := (keep i).trans (sub i)
  refine ⟨kept,small,?_,?_⟩
  · rw [sq,mul_assoc]
    exact mass.trans (Nat.mul_le_mul_left _ gain)
  intro R P a b u z s t A B X Y river first last distinct hu hz hs ht
    left nx ox lx right ny oy ly budget
  obtain ⟨x,C,onX,rc,nc,_,lc,deadC,bestC⟩ := outgoing P u ((keep P).subset hu)
  obtain ⟨y,D,onY,rd,nd,_,ld,deadD,bestD⟩ := incoming P z hz
  change Route rows u x C at rc
  change Route mid y z D at rd
  have live (j) (m : j ∈ D) : mid j ≠ [] := by
    obtain ⟨w,hw⟩ := rd.active m
    intro e
    simp [e] at hw
  have ok := labels keep river first last ht distinct nc deadC nd live deadD
  have order := reserve_order free (listBefore_of_sublist (ss R) (small R) river)
    (first.lift ss small) (last.lift ss small) rc (rd.lift ss sub) onX
    ((sub P).subset onY) ok (by omega)
  have le := bestC s X ((small P).subset hs) (left.lift ss small) nx ox lx
  have ge := bestD t Y ((keep P).subset ht) (right.lift simple keep) ny oy ly
  have on := List.idxOf_lt_length_of_mem ((small P).subset ht)
  have strict : (rows P).idxOf t < (rows P).idxOf s := by
    have := order.2.2
    omega
  have ne : t ≠ s := fun eq => strict.ne (congrArg (rows P).idxOf eq)
  exact (listBefore_total ht hs ne).resolve_right fun rev =>
    (lt_asymm strict (listBefore_of_sublist (ss P) (small P) rev).2.2)

end OnlineReachabilityPreservers.Detour.Corridor
