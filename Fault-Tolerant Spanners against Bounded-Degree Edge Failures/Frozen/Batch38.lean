prelude
import Host38
namespace Branch38
open JointCover Fabric Sample
variable {I : Type} [DecidableEq I] {X : I → Type}
    {laws : ∀ i, List (X i)} {ok : ∀ i, X i → Prop}
    {D B : Nat} {js : List I} {d : ∀ i, X i}

def put (i : I) (x : X i) (s : ∀ j, X j) : ∀ j, X j :=
  fun j => if h : i=j then h ▸ x else s j

def product (d : ∀ i, X i) (laws : ∀ i, List (X i)) : List I → List (∀ i, X i)
  | [] => [d]
  | i::l => (laws i).flatMap fun x => (product d laws l).map (put i x)

theorem sizeProduct (j : I) : (product d laws (j::js)).length =
    (laws j).length * (product d laws js).length := by
  rw [product,List.length_flatMap]
  simp only [List.length_map]
  exact mconst _ _

theorem projection (i : I) (hi : i ∈ js) (w : X i → Nat) :
    mass (product d laws js) (fun s => w (s i))*(laws i).length =
      (product d laws js).length*mass (laws i) w := by
  induction js with
  | nil => contradiction
  | cons j js ih =>
    rw [sizeProduct,product,mjoin]
    simp only [mapMass]
    by_cases h : j=i
    · subst j
      simp only [put,↓reduceDIte,mconst,WalkMix.left]
      ac_rfl
    · simp only [put,h,↓reduceDIte,mconst]
      rw [Nat.mul_assoc,ih ((List.mem_cons.mp hi).resolve_left (Ne.symm h)),Nat.mul_assoc]

theorem together (h : ∀ i ∈ js, risk (laws i) (ok i) B D) :
    risk (product d laws js) (fun s => ∀ i ∈ js, ok i (s i)) (js.length*B) D := by
  let l := product d laws js
  constructor
  · induction js with
    | nil => exact Nat.le_refl _
    | cons i js ih =>
      rw [sizeProduct]
      exact Nat.mul_pos (h i (.head _)).1 (ih fun k hk => h _ (.tail _ hk))
  · have one (i : I) (hi : i ∈ js) :
        count l (fun s => ¬ok i (s i))*D ≤ l.length*B := by
      apply Nat.le_of_mul_le_mul_right _ (h i hi).1
      rw [Nat.mul_right_comm,count,projection (d := d) (laws := laws) i hi (fun x => bit (¬ok i x))]
      rw [Nat.mul_assoc,Nat.mul_assoc,Nat.mul_comm B]
      exact Nat.mul_le_mul_left _ (h i hi).2
    apply Nat.le_trans (weighted (w := fun s => mass js (fun i => bit (¬ok i (s i)))*D) ?_)
    · rw [mscale,swapMass l js (fun s i => bit (¬ok i (s i))),← mscale]
      apply Nat.le_trans (mono one)
      rw [mconst]
      exact Nat.le_of_eq (by unfold l;ac_rfl)
    · intro s _ bad
      have he : ∃ i ∈ js, ¬ok i (s i) := by
        apply Classical.byContradiction
        exact fun hn => bad (fun i hi => Classical.byContradiction fun hh => hn ⟨i,hi,hh⟩)
      obtain ⟨i,hi,hf⟩ := he
      have hh := summand hi (fun i => bit (¬ok i (s i)))
      rw [yes hf] at hh
      exact Nat.le_mul_of_pos_left _ hh
end Branch38

namespace Event38
open LocalGraph Branch38
variable {U F I : Type} [DecidableEq U] [DecidableEq F] [DecidableEq I]
    {N W a T L c j B : Nat} {n P Q : I → Nat} {phys : F → U × U} {G : List F}
    {v : ∀ i, V (n i) → U} {js : List I}
    {solve : ∀ i, State (n i) → List (Answer (n i) U F)}

omit [DecidableEq U] in
theorem byIncident {m : Nat} {u : V m → U} (h : TraceBound.IncidentHost phys u G W L c) :
    Feasible phys u G W L c := fun f fit => h (graph f) (simple f) (fun _ he => (edge_order he).1) fit

theorem batch (windows : ∀ i ∈ js, Window (n i) N W a T (P i) (Q i))
    (nd : G.Nodup) (mg : 0 < G.length)
    (inj : ∀ i ∈ js, ∀ x y, v i x = v i y → x = y)
    (host : ∀ i ∈ js, Feasible phys (v i) G W L c)
    (hc : 0 < c) (hj : 400*j ≤ c) (hg : G.length*N^5 ≤ 2^j)
    (sol : ∀ i ∈ js, Solver phys (v i) G W L c N B (N^5) (solve i)) :
    risk (product (X := fun i => State (n i) × List F) (fun _ => (fun _ => false,[]))
      (fun i => run phys (v i) G L c (P i) (Q i) (solve i)) js)
      (fun s => ∀ i ∈ js, Complete phys (v i) G W a T L c (s i))
      (js.length*(1+(B+1))) (N^5) :=
  together (ok := fun i => Complete phys (v i) G W a T L c)
    fun i hi => simultaneous (windows i hi) nd mg (inj i hi) (host i hi) hc hj hg (sol i hi)
end Event38
