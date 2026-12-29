import VFTEmulators.PolicyArms
import VFTEmulators.ThinFamily
namespace VFTEmulators.Policy.Input
open Finset
open scoped Classical ENNReal
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {d : ℕ}
  (X : Input V) (f : ℕ) (c : Coins V d) {a e : Sym2 V} {p : V × V}

open Thin
local notation "N" => Fintype.card V
def L (n : ℕ) := Nat.clog 2 ((n+1)^8+1)
def K (n : ℕ) := L n ^ 2
theorem logbig (n : ℕ) : (n+1)^8 < 2^L n := Nat.le_pow_clog (by decide) _
theorem logpos (n : ℕ) : 0 < L n := by
  have h := logbig n
  have h0 : 0 < (n+1)^8 := by positivity
  by_contra! no
  rw [show L n = 0 by omega,pow_zero] at h
  omega
omit [DecidableEq V] in
theorem keyroom : Fintype.card (Key V) * (N+1)^2 < 2^L N := by
  have a : Fintype.card (Sym2 V) ≤ N*N := by simpa using Dual.graph_order (univ : Graph V)
  rw [Fintype.card_prod,Fintype.card_prod]
  apply lt_of_le_of_lt _ (logbig N)
  calc
    _ ≤ ((N+1)*(N+1)*((N+1)*(N+1)))*(N+1)^2 := by gcongr <;> nlinarith
    _ = (N+1)^6 := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)

def later (i : Key V) := (X.S f c).filter fun a =>
  X.rank i.1 < X.rank a ∧ (a,i.2) ∈ X.trials f c

theorem reduce (b : Bool) (B : Key V → Graph V) (sub : ∀ i, B i ⊆ X.later f c i) (h : ℕ) :
    ∃ R ⊆ X.S f c, R.card ≤ len (X.S f c).card (K N) (L N) ∧
      ∀ i, K N * (h+(f+1)) ≤ (B i).card →
        h ≤ ((B i).filter fun a => arm b a i.2 ∈ R).card := by
  have kp : 0 < K N := pow_pos (logpos N) _
  have ok (i : Key V) (j) (m : j ∈ B i) := (mem_filter.mp (sub i m)).2.2
  by_cases large : h ≤ (N+1)^2
  · refine Thin.family (X.S f c) B (fun i a => arm b a i.2) ?_ ?_ kp
      ((Nat.mul_le_mul_left _ large).trans_lt keyroom)
    · intro i j hj
      obtain ⟨a,m,rfl⟩ := mem_image.mp hj
      have mem := (mem_filter.mp (ok i a m)).2.2
      obtain ⟨ax,_,_,ay,_⟩ := (middle_iff (e := a) rfl).mp mem
      cases b
      · exact ay.2
      exact ax.2
    intro i e
    exact X.multiplicity f c _ b _ (fun a ha => ok i a (mem_filter.mp ha).1)
      (fun _ ha => (mem_filter.mp ha).2)
  refine ⟨∅,empty_subset _,by simp,fun i hi => ?_⟩
  have u := hi.trans (Dual.graph_order _)
  have l := Nat.mul_le_mul_right (h+(f+1)) kp
  nlinarith

def quota (n f : ℕ) := K n * (K n * (f*K n + (f+1)) + (f+1))

theorem chooseLater (hf : 0 < f) :
    ∃ R T : Graph V, R ⊆ X.S f c ∧ T ⊆ X.S f c ∧
      R.card ≤ 2*len (X.S f c).card (K N) (L N) ∧
      T.card ≤ len (X.S f c).card (f*K N) (L N) ∧
      ∀ i : Key V, quota N f ≤ (X.later f c i).card →
        ∃ a ∈ T, a ∈ X.later f c i ∧ arm true a i.2 ∈ R ∧ arm false a i.2 ∈ R := by
  obtain ⟨A,asub,asz,left⟩ := X.reduce f c true (X.later f c) (fun _ => Subset.rfl)
    (K N * (f*K N + (f+1)))
  let B := fun i : Key V => (X.later f c i).filter fun a => arm true a i.2 ∈ A
  obtain ⟨D,dsub,dsz,right⟩ := X.reduce f c false B (fun _ => filter_subset ..) (f*K N)
  let E := fun i : Key V => (B i).filter fun a => arm false a i.2 ∈ D
  have kp : 0 < K N := pow_pos (logpos N) _
  have sz : Fintype.card (Key V) < 2^L N :=
    (Nat.le_mul_of_pos_right _ (by positivity : 0 < (N+1)^2)).trans_lt keyroom
  obtain ⟨T,sub,small,pick⟩ := sample (X.S f c) E
    (fun _ => (filter_subset ..).trans ((filter_subset ..).trans (filter_subset ..)))
    (Nat.mul_pos hf kp) sz
  refine ⟨A ∪ D,T,union_subset asub dsub,sub,(card_union_le ..).trans (by omega),small,?_⟩
  intro i big
  obtain ⟨a,ha,ht⟩ := pick i (right i (left i big))
  obtain ⟨first,second⟩ := mem_filter.mp ha
  obtain ⟨later0,first0⟩ := mem_filter.mp first
  exact ⟨a,ht,later0,mem_union_left _ first0,mem_union_right _ second⟩

end
end VFTEmulators.Policy.Input
