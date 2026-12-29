import Directed.EmitSeparate
namespace Directed.Emit
open Poly Maker Finset
variable {V : Type} [Fintype V] [LinearOrder V] (G : V → V → Prop) [DecidableRel G]
    (U : Finset V) (a b : V)

def reach (S : Finset V) :=
  (Program.best G S (fun _ => (0:ℚ)) a b).isSome

theorem reach_iff (S : Finset V) : reach G a b S = true ↔ Can G S a b := by
  unfold reach
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨p,s⟩ := Program.dp_path h
    exact p.can s
  intro h
  obtain ⟨t,e,_⟩ := Program.best_min (u:=fun _ => (0:ℚ)) (fun _ => le_rfl) (Subset.refl S) h
  exact ⟨t,e⟩

def validMask (S : Finset V) :=
  decide (S ⊆ U) && reach G a b S && decide (∀ j ∈ S, reach G a b (S.erase j) ≠ true)

theorem mask_iff (S : Finset V) : validMask G U a b S = true ↔ S ∈ rowSet G U a b := by
  simp only [validMask,Bool.and_eq_true,decide_eq_true_eq,ne_eq,reach_iff,rowSet,
    Rational.essential,active,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨h,d⟩
    refine ⟨h,fun T t sub => Subset.antisymm ?_ sub⟩
    intro j m
    by_contra q
    exact d j m (t.2.mono (subset_erase.mpr ⟨sub,q⟩))
  rintro ⟨h,d⟩
  refine ⟨h,fun j m t => ?_⟩
  have e := d _ ⟨(erase_subset j S).trans h.1,t⟩ (erase_subset _ _)
  exact notMem_erase _ _ (e ▸ m : j ∈ S.erase j)

def index (V : Type) [Fintype V] [LinearOrder V] : V ≃ Fin (Fintype.card V) :=
  ((univ.orderIsoOfFin (card_univ (α:=V))).toEquiv.trans
    (Equiv.subtypeUnivEquiv fun i => mem_univ i)).symm

variable {n : ℕ} (ix : V ≃ Fin n)

def label (t : Bool) (S : Finset V) : Word (n+1) :=
  let f : Fin (n+1) → Bool := Fin.cons t (fun i => decide (ix.symm i ∈ S))
  ⟨Nat.ofBits f,Nat.ofBits_lt_two_pow f⟩

def payload (w : Word (n+1)) := univ.filter fun i => w.val.testBit (ix i).succ.val

omit [Fintype V] in
theorem flag (t : Bool) (S : Finset V) : (label ix t S).val.testBit 0 = t := by
  simp only [label,Nat.testBit_ofBits, Nat.zero_lt_succ, ↓reduceDIte]
  rfl

theorem payload_label (t : Bool) (S : Finset V) : payload ix (label ix t S) = S := by
  ext i
  simp only [payload,mem_filter,mem_univ,true_and,label,Nat.testBit_ofBits,
    (ix i).succ.isLt, ↓reduceDIte,Fin.eta,Fin.cons_succ,Equiv.symm_apply_apply,decide_eq_true_eq]

def labels (R : Finset (Finset V)) : (V ⊕ ↥R) ↪ Word (n+1) where
  toFun := Sum.elim (fun j => label ix false {j}) (fun S => label ix true S.val)
  inj' := by
    rintro (i|S) (j|T) h <;> simp only [Sum.elim_inl,Sum.elim_inr] at h
    · simpa [payload_label] using congrArg (payload ix) h
    · have := congrArg (fun w => w.val.testBit 0) h
      simp only [flag] at this
      contradiction
    · have := congrArg (fun w => w.val.testBit 0) h
      simp only [flag] at this
      contradiction
    · exact congrArg Sum.inr (Subtype.ext (by simpa [payload_label] using congrArg (payload ix) h))
end Directed.Emit
