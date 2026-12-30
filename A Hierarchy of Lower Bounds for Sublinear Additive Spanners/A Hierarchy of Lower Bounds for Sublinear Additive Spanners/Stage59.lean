import Equiv59
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)


variable {k : ℕ} (S : Stage l γ k V X Y) (p : Label F ≃ X) (s : Label J ≃ Y) (K : Keys X Y V)

theorem matchTransfer {left : X → V} {right : Y → V} {A : Finset (X × Y)}
    {a b : ℕ} {B : Basis V left right A d r} {C : Basis V left right A a b}
    (u : a=d) (v : C.mask=B.mask) (m : Matches B K) : Matches C K := by
  subst a
  refine ⟨?_,m.swap,m.valid,?_,?_⟩
  · unfold Orders allEdges;rw [v];exact m.order
  · unfold allEdges;rw [v];exact m.occurs
  unfold allEdges;rw [v];exact m.cuts

theorem startMatch (l : ℕ) (hg : 0<γ) (a : X ↪ V) (b : Y ↪ V)
    (sep : ∀ x y, a x≠b y) (A : Finset (X × Y)) (B : Basis V a b A γ 1)
    (m : Matches B K) : Matches (first l hg a b sep A B).B K := by
  have e : dist l γ 0=γ := by simp [dist]
  have c : ∃ C : Basis V a b A (dist l γ 0) ((2*l-1)^0), C.mask=B.mask := by
    rw [e,pow_zero];exact ⟨B,rfl⟩
  exact matchTransfer K e (Classical.choose_spec c) m

theorem fromBiclique (l m : ℕ) : Matches (biclique l m).B (direct (Fin m)) :=
  startMatch _ _ _ _ _ _ _ _ (matchDirect (Fin m))

theorem replaceMatch [Inhabited V] (hl : 2≤l) (hg : 0<γ) (m : Matches S.B K) :
    Matches (grow F J S p s hl hg).B (descend F J p s K (γ*(2*l-1)^(k+1))) := by
  let P := plugs F J S p s
  let t := γ*(2*l-1)^(k+1)
  have ht : 0<t := Nat.mul_pos hg (Nat.pow_pos (by omega))
  have h : (2*l-1)*(dist l γ k+2*(2*l-1)^k-S.h) ≤ 2*t := by
    unfold t;rw [pow_succ',← width]
    exact enough hg S.spread
  have bound := continueGap (t:=t) (l:=l) S.bound S.spread
  let B := promote F J P p s S.B S.low S.bound h (fun _ => rfl) (fun _ => rfl) hl ht
  let L := nextFloor F J P p s S.B S.low S.bound h (fun _ => rfl) (fun _ => rfl) hl ht
  let recast {a b : ℕ} (u : a = dist l γ (k+1)) (v : b=(2*l-1)^(k+1))
      (C : Basis (Expanded F J t V) (start F J t) (last F J t) (chosen F J p s S.pairs) a b)
      (H : Floor C (cost l t S.h)) (_w : cost l t S.h≤a ∧ a-cost l t S.h≤(γ-1)*b) :
      Σ C' : Basis (Expanded F J t V) (start F J t) (last F J t)
        (chosen F J p s S.pairs) (dist l γ (k+1)) ((2*l-1)^(k+1)), Floor C' (cost l t S.h) := by
    subst a b
    exact ⟨C,H⟩
  have eq {a b : ℕ} (u : a = dist l γ (k+1)) (v : b=(2*l-1)^(k+1))
      (C : Basis (Expanded F J t V) (start F J t) (last F J t) (chosen F J p s S.pairs) a b)
      (H : Floor C (cost l t S.h)) (w : cost l t S.h≤a ∧ a-cost l t S.h≤(γ-1)*b) :
      (recast u v C H w).1.mask = C.mask := by
    subst a b;rfl
  have pos : 0<(2*l-1)^k := Nat.pow_pos (by omega)
  have gd : 0<dist l γ k := by unfold dist;positivity
  exact matchTransfer (B:=B) _ formula.symm (eq formula (pow_succ' _ _).symm B L bound)
    (matchStep F J P p s S.B K m S.low (fun _ => rfl) (fun _ => rfl) hl ht S.bound h pos gd)

end Tower
end
