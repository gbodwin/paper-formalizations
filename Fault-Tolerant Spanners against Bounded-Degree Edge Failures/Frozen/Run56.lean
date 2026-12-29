prelude
import Pick56
namespace Pure56
open JointCover Fabric Coordinate Moving Repair52 Prose51
variable {N h s k m p b T t W q D u x B r A : Nat} {G input K : Graph N}
variable {f β ell : Nat}
open Branch38

def cheap (N D t f : Nat) := t=1 ∨ N≤f ∨ N<threshold N (loss N D) D^40

instance decCheap (N D t f : Nat) : Decidable (cheap N D t f) := by
  unfold cheap;infer_instance

def launch (input : Graph N) (hn : 0<N) (pd : 0<D) (ht : 1≤t) (pf : 1≤f) :=
  if e : cheap N D t f then [input]
  else
    have a : 2≤t ∧ f≤N ∧ threshold N (loss N D) D^40 ≤ N := by unfold cheap at e;omega
    let u := U N D t
    let x := X N u
    let W := F N u f
    have w := selected hn pf a.2.1 a.1 a.2.2
    let z := config w.1 hn pd pf a.2.1 w.2.2.2.1 w.2.2.2.2
    Pack55.after input W (loss N D) u D x (splitGraph z input)

def claim (input : Graph N) (f t D : Nat) (Y : Graph N) :=
  ∃ b, b^t≤N ∧ Rounding.result id input Y f (if t=1 then 1 else Transfer54.stretch D t)
    (N*f*b*Prose51.factor N (loss N D) D (D*L N))

theorem theorem13 (hn : 0<N) (pd : 0<D) (ht : 1≤t) (pf : 1≤f) (ch : mode D β)
    (nd : input.Nodup) (loop : ∀ e ∈ input, e.1≠e.2) :
    risk (launch input hn pd ht pf) (claim input f t D) (N*N*2) (N^5) := by
  unfold launch
  split
  next e =>
    obtain ⟨b,hb,ny,⟨sub,walk⟩,len⟩ := keep nd hn pf e (D*L N)
    refine sure ⟨b,hb,ny,⟨sub,?_⟩,len⟩
    intro F nf hk i j l p
    obtain ⟨q,v,r,h⟩ := walk F nf hk i j l p
    have pos : 1≤Transfer54.stretch D t :=
      Nat.pow_pos (Nat.mul_pos (Nat.mul_pos (by decide) pd) (Nat.pow_pos ht))
    exact ⟨_,v,Nat.le_trans r (Nat.mul_le_mul_left _ (by split <;> omega)),h⟩
  next e =>
    have a : 2≤t ∧ f≤N ∧ threshold N (loss N D) D^40 ≤ N := by unfold cheap at e;omega
    have w := selected hn pf a.2.1 a.1 a.2.2
    have z := decompose w.1 hn pd pf a.2.1 w.2.2.2.1 w.2.2.2.2 nd loop
    have law := Pack55.afterCut w.1 hn ch (goodLoss N D) pf a.2.1 w.2.2.2.1 w.2.2.2.2 nd z.2.2
    have eq : claim input f t D = Pack55.success input f t (loss N D) D (D*L N) := by
      unfold claim Pack55.success
      simp [show t≠1 by omega]
    rw [eq];exact law
end Pure56
