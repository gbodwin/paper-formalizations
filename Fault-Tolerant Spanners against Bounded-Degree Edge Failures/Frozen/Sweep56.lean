prelude
import Service56
namespace Pure56
open JointCover Fabric Coordinate Moving Repair52 Prose51
variable {N h s k m p b T t W q D u x B r A : Nat} {G input K : Graph N}

variable {J : Type} [DecidableEq J] {Z : BoxList J (Fin N) b T} {js : List J}

def live {I : Type} (g : I → Fin N × Fin N) (D : List I) :=
  D.filter (fun a => decide ((g a).1 ≠ (g a).2))

theorem restore {I : Type} [DecidableEq I] {g : I → Fin N × Fin N} {D : List I}
    (nd : D.Nodup) {a : I → Graph N} (p : Embeds g id (live g D) G h B a) :
    ∃ z, Embeds g id D G h B z := by
  let z := fun i => if (g i).1 = (g i).2 then [] else a i
  refine ⟨z,?_,?_⟩
  · intro i hi
    unfold z
    split
    next e => exact ⟨by rw [e];exact .stay _,Nat.zero_le _,by simp⟩
    next e => exact p.1 i (List.mem_filter.mpr ⟨hi,decide_eq_true e⟩)
  · intro e
    have m := p.2 e
    rw [mjoin] at m
    rw [mjoin]
    apply Nat.le_trans _ m
    apply Nat.le_trans (subsetCost (X:=live g D) nd _ ?_)
    · apply mono
      intro i hi
      have ne := of_decide_eq_true (List.mem_filter.mp hi).2
      simp [z,ne]
    · intro i hi n
      have eq : (g i).1=(g i).2 := Classical.byContradiction
        (fun e => n (List.mem_filter.mpr ⟨hi,decide_eq_true e⟩))
      simp [z,eq]

def demand (q b T : Nat) := q*(2*(T*(b+b)))
def radius (k h : Nat) := 4*k*h
def length (k h : Nat) := Host.span (radius k h) k

def tryCut (G : Graph N) (Z : BoxList J (Fin N) b T) (js : List J) (k h t : Nat) :=
  match Repair52.run id G (wireEnds Z) (live (wireEnds Z) (js.flatMap (arcs Z))) (radius k h) k t with
  | .inl S => some S
  | .inr _ => none

theorem sweep (pad : PaddedPower id (power G h) js Z q (4*k))
    (pm : 0<m) (pk : 0<k) (big : N≤m^k) (rate : N*demand q b T<2^t) :
    match tryCut G Z js k h t with
    | some S => Pay id G S (LocalGraph.vs N) (radius k h) k m (demand q b T)
    | none => ∃ paths, Embeds (wireEnds Z) id (js.flatMap (arcs Z)) G (length k h) (t*length k h) paths := by
  have cov := ofPower Z pad
  let g := wireEnds Z
  let X := js.flatMap (arcs Z)
  have l (x) : load g (live g X) x ≤ demand q b T :=
    Nat.le_trans (filter_mass X _ _) (JointCover.budget cov.overlap cov.degree x)
  have sh (a) (ha : a ∈ live g X) : AtMost id G (radius k h) (g a) := by
    obtain ⟨j,hj,hj'⟩ := List.mem_flatMap.mp (List.mem_filter.mp ha).1
    obtain ⟨l,z⟩ := cov.short j hj a hj'
    exact substitute_bound z (fun e he => memPower.mp (z.2.2 _ he))
  have sol := Repair52.solve (D:=live g X) LocalGraph.mem pm pk (by rwa [LocalGraph.size]) (cov.unique.filter _)
    (fun _ a => of_decide_eq_true (List.mem_filter.mp a).2) l sh t (by rwa [LocalGraph.size])
  unfold tryCut
  cases e : Repair52.run id G g (live g X) (radius k h) k t with
  | inl S => rw [e] at sol;exact sol
  | inr a => rw [e] at sol;exact restore cov.unique sol
end Pure56
