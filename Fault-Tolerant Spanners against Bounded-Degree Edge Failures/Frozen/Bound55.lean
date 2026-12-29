prelude
import Apply55
namespace Pack55
open JointCover Coordinate Event38 Duo47 Select49 Corrected Branch38 ClusterLaw Prose51 Repair52
variable {u x N t D B W f q b ρ β : Nat}
  {G K input : Graph N}

variable {A s ell : Nat}
open Transfer54

def improved (input : Graph N) (f s B D ρ A ell : Nat) (Y : Graph N) :=
  ∃ c, c^s≤N^132 ∧ Rounding.result id input Y f ell
    (N*f*c*overhead N A*Prose51.factor N B D ρ)

theorem schedule14 (hn : 0<N) (pf : 1≤f) (he : 0<ell)
    (ch : mode D β) (pb : 0<B) (nd : input.Nodup) (ρ : Nat)
    (hi : ExactOrder.Improvement N s A ell) :
    improved input f s B D ρ A ell input ∨
    ∃ u x W, Scale N (depth N D ell) (threshold N B D) u x ∧
      W^(2*u)≤f^(2*u)*N ∧ f^(2*u)*N<(W+1)^(2*u) ∧
      ∀ p, cutOK input u W B D f x ρ p →
        risk (after input W B u D x p) (improved input f s B D ρ A ell) (N*N*2) (N^5) := by
  let j := dial D ell (L N)
  have stop := stopping hn he ch (ExactOrder.specialize hi)
  have convert {r b : Nat} {Y : Graph N} (bp : b^(max 1 j)≤N) (bound : r≤ell)
      (out : Rounding.result id input Y f r (N*f*b*Prose51.factor N B D ρ)) :
      improved input f s B D ρ A ell Y := by
    obtain ⟨c,hc,k⟩ := convert_price hn stop bp
    obtain ⟨ny,⟨sub,walk⟩,len⟩ := out
    refine ⟨c,hc,ny,⟨sub,?_⟩,Nat.le_trans len ?_⟩
    · intro F nf hk i a w p
      obtain ⟨l,z,e,h⟩ := walk F nf hk i a w p
      exact ⟨l,z,Nat.le_trans e (Nat.mul_le_mul_left _ bound),h⟩
    · rw [Nat.mul_assoc (N*f) c]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ k)
  rcases schedule13 hn (Nat.le_max_left 1 j) pf ch pb nd ρ with ⟨b,hb,o⟩|⟨u,x,W,two,z,l,r,h⟩
  · exact .inl (convert hb he o)
  refine .inr ⟨u,x,W,z,l,r,?_⟩
  intro p ok
  have bound : Transfer54.stretch D (max 1 j) ≤ ell := by
    rw [Nat.max_eq_right (by omega : 1≤j)];exact (maximal D ell (L N) he).2.1
  have m := Duo47.map_risk (g:=id) (Q:=improved input f s B D ρ A ell) (h p ok)
    (fun _ a => by obtain ⟨_,bp,g⟩ := a;exact convert bp bound g)
  rw [List.map_id] at m
  exact m

def safe (input : Graph N) (l : List (Graph N)) :=
  if 0<l.length then l else [input]

theorem combine {Q : Graph N → Prop} {ps : List (Graph N × Graph N)} {a : Nat}
    (cut : risk ps (cutOK input u W B D f x ρ) a (N^5))
    (service : ∀ p, cutOK input u W B D f x ρ p →
      risk (after input W B u D x p) Q (N*N*2) (N^5)) :
    risk (thenDraw ps (fun p => safe input (after input W B u D x p))) Q (a+N*N*2) (N^5) := by
  apply Branch38.joint cut
  · intro p _
    unfold safe
    split
    · assumption
    · exact Nat.zero_lt_succ _
  · intro p _ h
    have law := service p h
    unfold safe
    split
    next => exact law
    next no => exact False.elim (no law.1)
end Pack55
