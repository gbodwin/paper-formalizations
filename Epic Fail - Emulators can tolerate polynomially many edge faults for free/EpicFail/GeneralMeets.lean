import EpicFail.MeetCover
import EpicFail.OddReduction
noncomputable section
namespace EpicFail.Odd
variable {V : Type*} [DecidableEq V] [Fintype V] {H : Edges V} {B : Blocks V}
  {r : Sym2 V → ℕ} {h m D f q : ℕ}

theorem dispersion_raw (simple : ∀ x, s(x,x) ∉ H) (hi : Set.InjOn r (H : Set _))
    (hd : Double H r (2*h+1) B) (sparse : ∀ a ∈ H, (partners B a).card ≤ m)
    (bound : ∀ u, (incident H u).card ≤ D) (pos : 0 < h)
    (S : Finset (Record V)) (valid : ∀ p ∈ S, Valid H r B h p) :
    collisions S endpoints ≤ 2*(H.card*((m+1)*(2*((2*h-1)*positionCost h m D)))) := by
  obtain ⟨A,ha,mem⟩ := unordered_cover simple hi hd sparse bound pos
  let pairs := fun z => (S.filter fun p => endpoints p = z).offDiag
  have props : ∀ z, ∀ a ∈ pairs z, a.1 ∈ S ∧ a.2 ∈ S ∧ endpoints a.1 = z ∧
      endpoints a.2 = z ∧ a.1 ≠ a.2 := by
    intro z a h
    obtain ⟨h1,h2,ne⟩ := Finset.mem_offDiag.mp h
    obtain ⟨h1,e1⟩ := Finset.mem_filter.mp h1
    obtain ⟨h2,e2⟩ := Finset.mem_filter.mp h2
    exact ⟨h1,h2,e1,e2,ne⟩
  have dis : (↑(Finset.univ : Finset (V × V)) : Set (V × V)).PairwiseDisjoint pairs := by
    intro z _ w _ ne
    exact Finset.disjoint_left.mpr fun a hz hw =>
      ne ((props z a hz).2.2.1.symm.trans (props w a hw).2.2.1)
  have aux : ∀ a ∈ Finset.univ.biUnion pairs, Valid H r B h a.1 ∧ Valid H r B h a.2 ∧
      (line a.1,line a.2) ∈ A := by
    intro a h
    obtain ⟨z,_,hz⟩ := Finset.mem_biUnion.mp h
    obtain ⟨h1,h2,e1,e2,ne⟩ := props z a hz
    exact ⟨valid _ h1,valid _ h2,mem _ _ (valid _ h1) (valid _ h2) (e1.trans e2.symm) ne⟩
  change (∑ z, (pairs z).card) ≤ _
  rw [← Finset.card_biUnion dis]
  refine (Finset.card_le_card_of_injOn (fun a => (line a.1,line a.2))
    (fun a hu => (aux a hu).2.2) ?_).trans ha
  intro a ha b hb eq
  exact Prod.ext (line_inj (aux a ha).1 (aux b hb).1 (Prod.mk.inj eq).1)
    (line_inj (aux a ha).2.1 (aux b hb).2.1 (Prod.mk.inj eq).2)

def meetFactor (h : ℕ) := 24 + 20*(2*h-1)*(unitCost h 4)^2*24^(2*h-2) +
  40*(2*h-1)*unitCost h 4*24^(2*h-1)

theorem factor_pos (h : ℕ) : 24 ≤ meetFactor h :=
  (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)

theorem normalize (hf : 1 ≤ f) (h q j : ℕ) :
    2*(j*((4*f+1)*(2*((2*h-1)*positionCost h (4*f) (24*q))))) ≤
      meetFactor h * j * (f^(2*h+1)*q^(2*h+1-3) + f^(h+1)*q^(2*h+1-2)) := by
  have scale : unitCost h (4*f) ≤ unitCost h 4 * f^h := by
    unfold unitCost
    rw [mul_assoc (h+1) _ (f^h),← mul_pow]
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    rw [mul_right_comm (4+1)]
    exact Nat.mul_le_mul_right _ (by omega)
  have up : positionCost h (4*f) (24*q) ≤
      (unitCost h 4*f^h)^2*(24*q)^(2*h-2)+2*(unitCost h 4*f^h)*(24*q)^(2*h-1) :=
    Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left scale _))
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ scale))
  let A := 20*(2*h-1)*(unitCost h 4)^2*24^(2*h-2)
  let B := 40*(2*h-1)*unitCost h 4*24^(2*h-1)
  have ca : A ≤ meetFactor h := (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have cb : B ≤ meetFactor h := Nat.le_add_left _ _
  refine (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left j
    (Nat.mul_le_mul (show 4*f+1 ≤ 5*f by omega)
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ up))))).trans ?_
  rw [mul_add (meetFactor h * j)]
  refine le_trans ?_ (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ca))
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ cb)))
  unfold A B
  rw [show 2*h+1-3 = 2*h-2 by omega,show 2*h+1-2 = 2*h-1 by omega,
    pow_succ f (2*h),pow_succ f h,mul_comm 2 h,pow_mul f h 2,mul_pow,mul_pow (24:ℕ)]
  exact le_of_eq (by ring)

theorem general_dispersion (hh : 1 ≤ h) : DispersionInput h (meetFactor h) := by
  intro W _ _ J ρ β f q hf _ simple hi hd sparse bound _ _ P valid
  refine (dispersion_raw simple hi hd sparse bound hh (J.sigma P) ?_).trans (normalize hf h q _)
  intro p hp
  obtain ⟨he,hl⟩ := Finset.mem_sigma.mp hp
  exact valid _ he _ hl

end EpicFail.Odd
