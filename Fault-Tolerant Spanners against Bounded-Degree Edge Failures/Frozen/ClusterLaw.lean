prelude
import TraceTransfer
namespace ClusterLaw
open TraceBound LocalGraph JointCover Fabric Lottery
variable {J : Type} [DecidableEq J] {n : J → Nat} {N W T : Nat} {js : List J}
abbrev Draw (n : J → Nat) := ∀ j, State (n j)
def overwrite (j : J) (x : State (n j)) (f : Draw n) : Draw n :=
  fun i => if he : j = i then he ▸ x else f i
def draws (n : J → Nat) (W : Nat) : List J → List (Draw n)
  | [] => [fun _ _ => false]
  | j::l => (samples (n j) (sampler (n j) W)).flatMap fun x =>
    (draws n W l).map (overwrite j x)

theorem lengths (j : J) : (draws n W (j::js)).length =
    (samples (n j) (sampler (n j) W)).length * (draws n W js).length := by
  rw [draws,List.length_flatMap]
  simp only [List.length_map]
  exact mconst _ _

def Pass (W T : Nat) (js : List J) (f : Draw n) :=
  ∀ j ∈ js, WalkMix.Certificate W (20*T) 32 (f j)

theorem marginal (r : ∀ j ∈ js, LogRange (n j) N W T) (i : J) (hi : i ∈ js) :
    Sample.count (draws n W js) (fun f => ¬ WalkMix.Certificate W (20*T) 32 (f i))*N^6 ≤
    (draws n W js).length := by
  induction js with
  | nil => contradiction
  | cons j js ih =>
    rw [lengths,Sample.count,draws,mjoin]
    simp only [mapMass]
    by_cases he : j = i
    · subst j
      simp only [overwrite,↓reduceDIte,mconst,WalkMix.left]
      rw [Nat.mul_assoc,Nat.mul_comm (samples (n i) (sampler (n i) W) |>.length)]
      exact Nat.mul_le_mul_left _ (log_supply (r i (.head _))).2
    · simp only [overwrite,he,↓reduceDIte,mconst]
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (ih (fun k hk => r k (.tail _ hk))
        ((List.mem_cons.mp hi).resolve_left (Ne.symm he)))

theorem all (r : ∀ j ∈ js, LogRange (n j) N W T) (hp : 0 < N) (hj : js.length ≤ N*N) :
    safe (draws n W js) (Pass W T js) (N^4) := by
  constructor
  · clear hj
    induction js with
    | nil => exact Nat.le_refl _
    | cons j js ih =>
      rw [lengths]
      exact Nat.mul_pos (log_supply (r j (.head _))).1 (ih (fun k hk => r k (.tail _ hk)))
  · apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hp hp)
    rw [Nat.mul_assoc,← Nat.pow_two,← Nat.pow_add,Nat.mul_comm (draws _ _ _).length,Nat.pow_two N]
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ hj)
    apply Rounding.union (fails := fun j f => ¬ WalkMix.Certificate W (20*T) 32 (f j))
    · intro f _ h
      apply Classical.byContradiction
      intro bad
      exact h (fun j h' => Classical.byContradiction fun hx => bad ⟨j,h',hx⟩)
    · exact marginal r
end ClusterLaw
