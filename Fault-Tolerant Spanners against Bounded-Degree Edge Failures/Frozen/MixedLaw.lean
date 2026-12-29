prelude
import RandomGraph
namespace Mixed
open JointCover LocalGraph Lottery TraceBound ClusterLaw Fabric
section
variable {n N W T L C : Nat} {U F J : Type} [DecidableEq U] [DecidableEq F] [DecidableEq J]
  {phys : F → U × U} {v : V n → U} {G K input : List F}

theorem local_call (r : Sharp.Range n N W T) (nd : G.Nodup)
    (inj : ∀ x y, v x = v y → x = y) (host : IncidentHost phys v G W L C) :
    (∃ out, Algorithm phys v G W L C out) ∧
    ∀ out, Algorithm phys v G W L C out →
      safe ((samples n (sampler n W)).map out)
        (fun H => WalkMix.Quality phys v G H W L C (40*T) 32) (N^6) := by
  refine ⟨incident host,?_⟩
  intro out ho
  apply (Sharp.supply r).map
  rintro f ⟨_,_,reg,s,a⟩
  obtain ⟨p,hp,eq⟩ := ho f (WalkMix.fits reg)
  rw [eq]
  have w := r.window.1
  exact WalkMix.quality (by have := w.low;omega) reg s a nd inj hp

end
variable {J : Type} [DecidableEq J] {n : J → Nat} {N W T r : Nat} {js : List J}
def Eligible (r N W T : Nat) := 0 < r ∧ (7*W ≤ r → Sharp.Range r N W T)
def Test (W T : Nat) (f : State r) := 7*W ≤ r → WalkMix.Certificate W (40*T) 32 f

def sample (r W : Nat) : List (State r) :=
  if 7*W ≤ r then samples r (sampler r W) else [fun _ => false]
theorem single (h : Eligible r N W T) :
    safe (sample r W) (Test W T) (N^6) := by
  unfold sample
  split
  · rename_i hh
    exact TraceBound.lift (Sharp.supply (h.2 hh)) (fun _ he _ => he)
  · rename_i hh
    simp [safe,Sample.count,Test,hh]

def draws (n : J → Nat) (W : Nat) : List J → List (Draw n)
  | [] => [fun _ _ => false]
  | j::l => (sample (n j) W).flatMap fun x =>
    (draws n W l).map (overwrite j x)

theorem lengths (j : J) : (draws n W (j::js)).length =
    (sample (n j) W).length * (draws n W js).length := by
  rw [draws,List.length_flatMap]
  simp only [List.length_map]
  exact mconst _ _

def Pass (W T : Nat) (js : List J) (f : Draw n) :=
  ∀ j ∈ js, Test W T (f j)

theorem marginal (r : ∀ j ∈ js, Eligible (n j) N W T) (i : J) (hi : i ∈ js) :
    Sample.count (draws n W js) (fun f => ¬ Test W T (f i))*N^6 ≤
    (draws n W js).length := by
  induction js with
  | nil => contradiction
  | cons j js ih =>
    rw [lengths,Sample.count,draws,mjoin]
    simp only [mapMass]
    by_cases he : j = i
    · subst j
      simp only [overwrite,↓reduceDIte,mconst,WalkMix.left]
      rw [Nat.mul_assoc,Nat.mul_comm (sample (n i) W |>.length)]
      exact Nat.mul_le_mul_left _ (single (r i (.head _))).2
    · simp only [overwrite,he,↓reduceDIte,mconst]
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (ih (fun k hk => r k (.tail _ hk))
        ((List.mem_cons.mp hi).resolve_left (Ne.symm he)))

theorem all (r : ∀ j ∈ js, Eligible (n j) N W T) (hp : 0 < N) (hj : js.length ≤ N*N) :
    safe (draws n W js) (Pass W T js) (N^4) := by
  constructor
  · clear hj
    induction js with
    | nil => exact Nat.le_refl _
    | cons j js ih =>
      rw [lengths]
      exact Nat.mul_pos (single (r j (.head _))).1 (ih (fun k hk => r k (.tail _ hk)))
  · apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hp hp)
    rw [Nat.mul_assoc,← Nat.pow_two,← Nat.pow_add,Nat.mul_comm (draws _ _ _).length,Nat.pow_two N]
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ hj)
    apply Rounding.union (fails := fun j f => ¬ Test W T (f j))
    · intro f _ h
      apply Classical.byContradiction
      intro bad
      exact h (fun j h' => Classical.byContradiction fun hx => bad ⟨j,h',hx⟩)
    · exact marginal r
end Mixed
