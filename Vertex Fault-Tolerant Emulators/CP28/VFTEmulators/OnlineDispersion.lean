import VFTEmulators.TwoSteps
namespace VFTEmulators.Chrono
open Finset VFTEmulators.Inter Live Length
open scoped Classical ENNReal
noncomputable section
variable {V B : Type} [DecidableEq V] [DecidableEq B] [Fintype V] {k d f b : ℕ}
  {X : Input V} {hd : 0 < d} {t : Length.Tape V d k}
  {D : View B (span X f b hd t) k} {e : Sym2 B}
  (real : Realizes X f b hd t D) (τ : ℕ)

def mass (D : View B (span X f b hd t) k) (τ j : ℕ) (e : Sym2 B) :=
  ∑ uv ∈ psi D τ j e, (localWords (Length.pre X f b hd t (projectEdge D.π e)).1 b j uv).card

include real
theorem online {A j : ℕ} (he : e ∈ D.G)
    (h : mass D τ j e ≤ A*d^j) (pos : 0 < τ)
    (lim : 2*((j+1)*2) ≤ τ) (big : 8*k*((j+1)*2)*A ≤ τ) :
    4*k*(∑ uv ∈ psi D τ j e, (rejected D τ j e uv).card) ≤ d^j := by
  have ins := D.inc e he
  have inside := Length.input X f b hd t ins
  have pre : (Length.pre X f b hd t (projectEdge D.π e)).1 <+:
      (state X f b hd t X.order).1 :=
    (List.prefix_append ..).trans (post_prefix X f b hd t ins)
  refine dispersion D τ he pre real.loc ?_ ?_ h pos lim big
  · exact fun x hx => X.simple x x (Length.input X f b hd t hx) rfl
  intro a ha lt
  rw [real.rank,real.rank] at lt
  exact List.mem_toFinset.mp (((viewAt X f b hd t inside).1 _).mpr ⟨D.inc a ha,lt⟩)

theorem mass_two (he : e ∈ D.G) (hb : 0 < b) (hk : 2 ≤ k) :
    mass D τ 1 e ≤ 2*b*f := by
  let a := projectEdge D.π e
  have ins := D.inc e he
  have inside := Length.input X f b hd t ins
  have count := two_count D τ he hb real.loc (fun u m => List.mem_toFinset.mp (D.inc u m))
  unfold mass
  apply le_trans _ (Nat.mul_le_mul_right f count)
  rw [← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro uv m
  obtain ⟨x,y,z,eq,rfl,safe,adj,lt⟩ := two_form D τ he m
  rw [real.rank,real.rank] at lt
  have old := List.mem_toFinset.mp (((viewAt X f b hd t inside).1 _).mpr
    ⟨D.inc _ adj,lt⟩)
  rw [proj_pair] at old
  have ea : a = s(D.π x,D.π y) := by unfold a;rw [eq,proj_pair]
  have force := (actualRecord X f b hd t).witness _ ins
  have fa := orient_force ea force
  rw [real.fault] at safe
  apply common hk old safe _ fa
  intro u v mem
  have earlier := List.mem_toFinset.mpr mem
  obtain ⟨m,lt⟩ := ((viewAt X f b hd t inside).1 _).mp earlier
  have eg := Length.input X f b hd t m
  obtain ⟨_,_,_,_,past,price⟩ := X.splitAt inside
  exact ⟨⟨X.simple _ _ eg,eg⟩,⟨X.simple _ _ eg,(Length.sub X f b hd t _).2 earlier⟩,
    (price _ ((past _).mp lt)).trans_eq (congrArg X.W ea)⟩

theorem dispersed_two (he : e ∈ D.G) (hk : 2 ≤ k) (hb : b = 32*k*d)
    (lim : 8 ≤ τ) (big : 8*k*4*(64*k*f) ≤ τ) :
    4*k*(∑ uv ∈ psi D τ 1 e, (rejected D τ 1 e uv).card) ≤ d := by
  have p : 0 < b := by rw [hb];positivity
  have budget : mass D τ 1 e ≤ (64*k*f)*d^1 := by
    apply (mass_two real τ he p hk).trans
    rw [hb];exact le_of_eq (by ring)
  simpa using online real τ he budget (by omega) lim big
end
end VFTEmulators.Chrono
