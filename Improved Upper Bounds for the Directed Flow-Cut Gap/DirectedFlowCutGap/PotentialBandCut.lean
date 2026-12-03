import DirectedFlowCutGap.BinaryFractionalWalkOracle
import DirectedFlowCutGap.LevelCut
import Mathlib.Data.Nat.ModEq

/-! A single nonnegative vertex potential can certify directed demand
separation. The shifted bands cut exactly the arcs that increase the
band index, with a count bounded by that arc's potential increment. -/
namespace DirectedFlowCutGap.PotentialBandCut

open BinaryFractionalWalkOracle (graph)

open scoped NNReal ENNReal BigOperators

variable {n period : Nat}

def band (period shift coordinate : Nat) : Nat := (coordinate+shift)/period

def cut (A : Vector (Vector Bool n) n) (potential : Fin n → Nat) (period shift : Nat) :
    Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => A[p.1.val][p.2.val] = true ∧
    band period shift (potential p.1) < band period shift (potential p.2)

theorem cut_edges (A : Vector (Vector Bool n) n) (potential : Fin n → Nat) (period shift : Nat) :
    cut A potential period shift ⊆ graphEdges (graph A) := by
  intro e he
  exact (mem_graphEdges _ _).mpr (Finset.mem_filter.mp he).2.1

private theorem band_advance (a b period shift : Nat) (positive : 0 < period)
    (distance : a+period ≤ b) : band period shift a < band period shift b := by
  unfold band
  have shifted : (a+shift)+period ≤ b+shift := by omega
  have placed := Nat.div_le_div_right (c := period) shifted
  rw [Nat.add_div_right _ positive] at placed
  omega

theorem cut_demands (A : Vector (Vector Bool n) n) (potential : Fin n → Nat)
    (positive : 0 < period) (shift : Nat) (demands : Set (Fin n × Fin n))
    (separated : ∀ s t, (s,t) ∈ demands → Nonempty (SimplePath (graph A) s t) →
      potential s+period ≤ potential t) :
    IsIntegralEdgeCut (graph A) (cut A potential period shift) demands := by
  intro s t requested path
  let low := band period shift (potential s)
  have higher := band_advance _ _ period shift positive (separated s t requested ⟨path⟩)
  obtain ⟨i,head,tail⟩ := path.exists_adjacent_break (fun v => band period shift (potential v) ≤ low)
    le_rfl (not_le.mpr higher)
  refine ⟨path.edgeAt i,path.edgeAt_mem_edges i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
  exact ⟨path.adjacent i,head.trans_lt (lt_of_not_ge tail)⟩

def shifts (period a b : Nat) : Finset Nat :=
  (Finset.range period).filter fun k => band period k a < band period k b

private theorem crossing_residue {a b period k : Nat} (positive : 0 < period) (mono : a ≤ b)
    (crossed : band period k a < band period k b) :
    period ≤ (a+k)%period+(b-a) := by
  have split : b+k = (a+k)+(b-a) := by omega
  have moved := (Nat.le_div_iff_mul_le positive).mp (Nat.succ_le_of_lt crossed)
  unfold band at moved
  rw [Nat.succ_mul,split,Nat.mul_comm ((a+k)/period) period] at moved
  have original := Nat.mod_add_div (a+k) period
  omega

theorem shifts_card {period a b : Nat} (positive : 0 < period) (mono : a ≤ b) :
    (shifts period a b).card ≤ b-a := by
  let d := b-a
  let position := fun k => (a+k)%period+d-period
  have injective : Set.InjOn position (shifts period a b) := by
    intro x hx y hy equal
    obtain ⟨smallX,crossX⟩ := Finset.mem_filter.mp hx
    obtain ⟨smallY,crossY⟩ := Finset.mem_filter.mp hy
    have rx := crossing_residue positive mono crossX
    have ry := crossing_residue positive mono crossY
    have modSame : (a+x)%period = (a+y)%period := by
      change (a+x)%period+d-period = (a+y)%period+d-period at equal
      dsimp only [d] at equal
      omega
    exact ((Nat.ModEq.add_left_cancel' a modSame).eq_of_lt_of_lt
      (Finset.mem_range.mp smallX) (Finset.mem_range.mp smallY))
  have into : Set.MapsTo position (shifts period a b) (Finset.range d) := by
    intro k member
    have upper := Nat.mod_lt (a+k) positive
    have enough := crossing_residue positive mono (Finset.mem_filter.mp member).2
    dsimp only [d]
    apply Finset.mem_range.mpr
    change (a+k)%period+d-period < d
    omega
  exact (Finset.card_le_card_of_injOn position into injective).trans_eq (Finset.card_range d)

theorem edge_count (A : Vector (Vector Bool n) n) (potential : Fin n → Nat)
    (positive : 0 < period) (u v : Fin n) (monotone : potential u ≤ potential v) :
    ((Finset.range period).filter fun shift => (u,v) ∈ cut A potential period shift).card ≤
      potential v-potential u := by
  refine (Finset.card_le_card ?_).trans (shifts_card positive monotone)
  intro k hk
  obtain ⟨limited,crossed⟩ := Finset.mem_filter.mp hk
  exact Finset.mem_filter.mpr ⟨limited,(Finset.mem_filter.mp crossed).2.2⟩

end DirectedFlowCutGap.PotentialBandCut
