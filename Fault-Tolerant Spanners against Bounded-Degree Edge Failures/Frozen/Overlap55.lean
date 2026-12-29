prelude
import Law55
import Same54
namespace Pack55
open JointCover Coordinate Event38 Duo47 Select49 Corrected Branch38 ClusterLaw Prose51 Repair52
variable {u x N t D B W f q b ρ β : Nat}
  {G K input : Graph N}

def peak {V : Type} (g : V → Nat) : List V → Nat
  | [] => 1
  | a::l => max (g a) (peak g l)

theorem peak_ok {V : Type} (g : V → Nat) (l : List V)
    (p : 0<q) (m : ∀ v, g v≤q) :
    0<peak g l ∧ peak g l≤q ∧ ∀ v ∈ l, g v≤peak g l := by
  induction l with
  | nil => exact ⟨Nat.zero_lt_succ _,p,by simp⟩
  | cons a l z =>
    rw [peak]
    refine ⟨Nat.lt_of_lt_of_le z.1 (Nat.le_max_right _ _),Nat.max_le.mpr ⟨m a,z.2.1⟩,?_⟩
    intro v h
    rcases List.mem_cons.mp h with rfl|h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (z.2.2 v h) (Nat.le_max_right _ _)

def measured (cs : List (List (Fin N))) :=
  peak (fun v => mass (List.finRange cs.length) (fun i => if v ∈ cs.get i then 1 else 0)) (LocalGraph.vs N)

theorem calibrate {cs : List (List (Fin N))} (p : 0<q) (hq : q ≤ limit N u x)
    (lim : q^(β*u)≤N) (pad : Padded G (List.finRange cs.length) cs.get q) :
    0<measured cs ∧ measured cs≤limit N u x ∧ (measured cs)^(β*u)≤N ∧
      Padded G (List.finRange cs.length) cs.get (measured cs) := by
  obtain ⟨a,b,c⟩ := peak_ok _ (LocalGraph.vs N) p pad.overlap
  exact ⟨a,Nat.le_trans b hq,Nat.le_trans (Nat.pow_le_pow_left b _) lim,pad.clean,pad.distinct,
    fun v => c v (LocalGraph.mem v),pad.ball⟩
end Pack55
