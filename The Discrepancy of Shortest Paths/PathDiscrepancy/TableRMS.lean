import PathDiscrepancy.RawPaths
import PathDiscrepancy.CopyMass
import PathDiscrepancy.PathCounts

/-! Approved stronger proof investigation. All ordered pairs, including
the diagonal. The size and normalization both refer to the full graph. -/
namespace PathDiscrepancy.Grid
open Finset Ordered

theorem full_rate {n m d k M B : ℕ} (pos : 0 < k)
    (mass : m*d^3 ≤ B*M) (many : n*(k+1) ≤ m)
    (size : n ≤ (1024*k*(4*d))^2) :
    n*(n^2)^2 ≤ (4096^6 * B^2 * k^4) * M^2 := by
  have low : n*k*d^3 ≤ B*M := (Nat.mul_le_mul_right _
    ((Nat.mul_le_mul_left n (Nat.le_succ k)).trans many)).trans mass
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos pos (n := 2))
  calc
    _ = n^3*(n*k)^2 := by ring
    _ ≤ ((1024*k*(4*d))^2)^3*(n*k)^2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left size _)
    _ = (4096^6*k^6)*(n*k*d^3)^2 := by ring
    _ ≤ (4096^6*k^6)*(B*M)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left low _)
    _ = _ := by ring

def rmsLoss (k : ℕ) := 4096^6 * (4608*(16*(2+2)+2)^2)^2 * k^4

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

theorem Input.full_rms (ext : RMS.LarsenSpectral.{0,0,_} R)
    {k n d : ℕ} (h : Input R 1048576 2 n) (eq : h.L = 4*d)
    (unit : 1 ≤ h.D) (exp : h.k = k) (factor : h.F = 1024*k) (pos : 0 < k) :
    ∃ (C : Finset R) (K : Finset (Site C)) (a : K → K → Prop)
      (w : K → K → R) (T : K → K → List K),
      K.card = h.L*h.m ∧ Shortcuts.System a w T ∧
      RMS.Lower (univ : Finset (K × K)) univ (fun e => (T e.1 e.2).toFinset) K.card (rmsLoss k) := by
  have len := h.len
  obtain ⟨C,K,f,a,w,T,card,inj,sys,geo⟩ := h.raw_paths (by omega) unit
  have layered : LayeredInput h.P (nodes h.L h.m)
      (fun i => (walks h.L h.j h.f i).toFinset) Prod.fst (4*d) h.M := by
    rw [← eq]
    exact h.layered
  have size : 4*d ≤ 2^k := by rw [← eq,← exp]; exact h.size
  have many : (nodes h.L h.m).card * (k+1) ≤ h.P.card := by
    rw [count_nodes,← exp]; exact h.many
  have degree : (nodes h.L h.m).card * h.M ≤ 2*(h.P.card*(4*d)) := by
    rw [count_nodes,← eq]; exact h.degree
  obtain ⟨Y,low⟩ := Window.system ext layered k 2 size many degree h.pos (by omega)
    h.rising inj geo T (fun x y => geodesic sys.pos (sys.shortest x y))
    (fun x y => ⟨(sys.shortest x y).1.1,(sys.shortest x y).1.2.1⟩)
  have good := h.scale
  rw [factor,eq] at good
  have wide : K.card ≤ (1024*k*(4*d))^2 := by rw [card,eq]; exact good
  have tall : K.card * (k+1) ≤ h.P.card := by rw [card,← count_nodes h.L h.m]; exact many
  have kn : 0 < K.card := by
    obtain ⟨i,hi⟩ := card_pos.mp h.pos
    rw [card,← count_nodes]
    exact (show 0 < (rows h.L h.j h.f i).card by rw [h.layered.length i hi]; exact len).trans_le
      (card_le_card (h.layered.inside i hi))
  have count : (univ : Finset (K × K)).card = K.card^2 := by
    rw [card_univ,Fintype.card_prod,Fintype.card_coe,pow_two]
  refine ⟨C,K,a,w,T,card,sys,by rw [count]; exact Nat.pow_pos kn,Y,subset_univ _,fun c => ?_⟩
  rw [count]
  exact full_rate pos (low c) tall wide

open PathDiscrepancy.Grid.Dyadic
theorem full_rms_family (ext : RMS.LarsenSpectral.{0,0,_} R) (sam : Sampling R) (m : ℕ) :
    ∃ (C : Finset R) (K : Finset (Site C)) (a : K → K → Prop)
      (w : K → K → R) (T : K → K → List K) (k : ℕ),
      m ≤ K.card ∧ 32 ≤ k ∧ 2^k ≤ K.card ∧ Shortcuts.System a w T ∧
      RMS.Lower (univ : Finset (K × K)) univ (fun e => (T e.1 e.2).toFinset) K.card (rmsLoss k) := by
  obtain ⟨k,hk,⟨s⟩⟩ := sam (max m 32)
  have big : 32 ≤ k := by omega
  obtain ⟨h,l,_,capEq,_,_,exp,factor,_⟩ := sample_data big s (le_refl (total k))
  have eq : h.L = 4*2^(k-2) := by
    rw [l,layers,show 4 = 2^2 by decide,← pow_add,Nat.add_sub_of_le (by omega : 2 ≤ k)]
  have unit : 1 ≤ h.D := by rw [capEq]; have := (live big).2.1; omega
  obtain ⟨C,K,a,w,T,card,sys,hard⟩ := h.full_rms ext eq unit exp factor (by omega)
  have le : 2^k ≤ K.card := by rw [card]; exact (logs big).1.trans h.big
  exact ⟨C,K,a,w,T,k,(show m ≤ k by omega).trans ((show k < 2^k from Nat.lt_two_pow_self).le.trans le),big,le,sys,hard⟩

end PathDiscrepancy.Grid
