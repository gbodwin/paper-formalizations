import Weighted.Uniform
namespace Directed.Weighted
open Finset
def pack (x y : ℕ) := (x+y)^2+x
theorem unpack {a b c d : ℕ} (h : pack a b = pack c d) : a=c ∧ b=d := by
  unfold pack at h
  have e : a+b = c+d := by
    rcases lt_trichotomy (a+b) (c+d) with u|u|u
    · nlinarith
    · exact u
    nlinarith
  rw [e] at h
  omega

variable {V : Type} [Fintype V] [LinearOrder V]
def idx (x : V) := (univ.sort (α:=V) (· ≤ ·)).idxOf x
theorem inj : Function.Injective (idx (V:=V)) := by
  intro x y h
  exact (List.idxOf_inj (l:=univ.sort (α:=V) (· ≤ ·)) (x:=x) (by simp)).mp h

@[instance_reducible]
def copyOrder (m : V → ℕ) : LinearOrder (Copies m) :=
  LinearOrder.lift' (fun x => pack (idx x.1) x.2.val) (by
    rintro ⟨a,i⟩ ⟨b,j⟩ h
    obtain ⟨e,k⟩ := unpack h
    have l : a=b := inj e
    subst b
    exact congrArg (Sigma.mk a) (Fin.ext k))

omit [LinearOrder V] in
theorem copy_lower (m : V → ℕ) (p : ∀ x, 0 < m x) :
    Fintype.card V ≤ Fintype.card (Copies m) :=
  Fintype.card_le_of_injective (start p) (fun _ _ h => congrArg Sigma.fst h)

@[instance_reducible]
def portOrder (k : ℕ) : LinearOrder (V ⊕ (V × Fin (k+1))) :=
  LinearOrder.lift' (Sum.elim (fun x => 2*idx x) (fun y => 2*pack (idx y.1) y.2.val+1)) (by
    rintro (x|⟨x,i⟩) (y|⟨y,j⟩) e <;> simp only [Sum.elim_inl,Sum.elim_inr] at e
    · exact congrArg Sum.inl (inj (by omega))
    · omega
    · omega
    have z : pack (idx x) i.val = pack (idx y) j.val := by omega
    exact congrArg Sum.inr (Prod.ext (inj (unpack z).1) (Fin.ext (unpack z).2)))

@[instance_reducible]
def decideClose (G : V → V → Prop) [DecidableRel G] (L : Finset V) : DecidableRel (close G L) :=
  fun a b => match e : Program.best G L (fun _ => (0:ℚ)) a b with
  | none => isFalse (by
      intro h
      obtain ⟨t,y,_⟩ := Program.best_min (fun _ => le_refl (0:ℚ)) (Subset.refl L) h
      rw [e] at y
      contradiction)
  | some _ => isTrue (by
      obtain ⟨p,q⟩ := Program.dp_path e
      exact p.can q)
end Directed.Weighted
