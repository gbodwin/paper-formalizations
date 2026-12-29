import VFTEmulators.TableSampler
namespace VFTEmulators.Dual
open Finset
noncomputable section
variable {n k f : ℕ}

def scaleCeiling (n f k : ℕ) := 4*(4*k*f)+(n+1)*(quotaScale k (4*k*f)+1)

def seek (n f k : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,1)
  | i+1 =>
    let a := seek n f k i
    let g := 4*k*f
    (if 4*g ≤ a.1 ∧ n*(16*k*k*g)^(k/2) < a.1^k then a.1 else a.1+1,
      a.2+(2*k+16))

theorem seek_eq (n f : ℕ) (hk : 0 < k) (i : ℕ) :
    seek n f k i = (min i (coverScale n f k),1+i*(2*k+16)) := by
  induction i with
  | zero => simp [seek]
  | succ i ih =>
    let d := coverScale n f k
    have h : scaleOK n (4*k*f) k d ∧ ∀ j < d, ¬scaleOK n (4*k*f) k j :=
      generalScale_exact _ _ hk
    simp only [seek,ih,Nat.succ_mul i,← add_assoc]
    by_cases le : i < d
    · have no := h.2 _ le
      unfold scaleOK quotaScale at no
      rw [min_eq_left le.le,min_eq_left le,ite_eq_right no]
    have good := h.1
    unfold scaleOK quotaScale at good
    rw [min_eq_right (le_of_not_gt le),min_eq_right (by change d ≤ i+1;omega),ite_eq_left good]

def parameters (n f k : ℕ) := seek n f k (scaleCeiling n f k)
theorem params (n f : ℕ) (hk : 0 < k) :
    parameters n f k = (coverScale n f k,1+scaleCeiling n f k*(2*k+16)) := by
  rw [parameters,seek_eq n f hk,min_eq_right (show coverScale n f k ≤ scaleCeiling n f k from
    scale_polynomial _ _ hk)]

def sortCharge : ℕ → ℕ
  | 0 => 4
  | 1 => 4
  | i+2 => sortCharge ((i+2+1)/2) + sortCharge ((i+2)/2) + 32*(i+2)+8
termination_by i => i

theorem sort_le (m : ℕ) : sortCharge m ≤ 64*m*m+4 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => rw [sortCharge]
    | 1 => rw [sortCharge];decide
    | i+2 =>
      rw [sortCharge]
      let a := (i+2+1)/2
      let b := (i+2)/2
      have l := ih a (by unfold a;omega)
      have r := ih b (by unfold b;omega)
      have e : i+2 = a+b := by unfold a b;omega
      have pa : 1 ≤ a := by unfold a;omega
      have pb : 1 ≤ b := by unfold b;omega
      change sortCharge a + sortCharge b + _ + _ ≤ _
      rw [e]
      nlinarith

def maxEdges (n f k : ℕ) := 2*generalCap n (4*k*f) k

theorem skip_large (hf : 0 < f) (hk : n < k) : n*n ≤ maxEdges n f k := by
  have h : 0 < k := by omega
  have le := (generalScale_exact n (4*k*f) h).1.1
  have pd : 0 < generalScale n (4*k*f) k := lt_of_lt_of_le (by positivity) le
  unfold maxEdges generalCap
  dsimp only
  have v : n ≤ 8*k*generalScale n (4*k*f) k :=
    le_trans (by omega : n ≤ 8*k) (Nat.le_mul_of_pos_right _ pd)
  have := Nat.mul_le_mul_right n v
  omega
end
end VFTEmulators.Dual
