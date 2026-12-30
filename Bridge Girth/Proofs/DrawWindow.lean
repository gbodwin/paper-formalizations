import LayerDraws
set_option autoImplicit false
namespace Bridge.Clean.Probability
open scoped Classical
open Dye
variable {W X Y : Type} {ws S : List W} {d t l n i : Nat}

def missed (S : List W) (i l : Nat) (v : List W) := ((v.drop i).take l) ⊆ S

theorem window (nd : ws.Nodup) (small : 16*S.length≤d)
    (room : d+2*n≤2*ws.length) (fit : i+l≤n) :
    8^l * count (draw ws n) (missed S i l) ≤ casesN ws.length n := by
  induction n generalizing ws i l with
  | zero =>
    rw [show l=0 by omega,Nat.pow_zero,Nat.one_mul,← number ws]
    exact sub.length_le
  | succ n ih =>
    rw [uniform,casesN]
    cases i with
    | succ i =>
      rw [← scale,← Dye.const ws]
      apply mon
      intro x m
      rw [← List.length_erase_of_mem m]
      exact ih (List.erase_sublist.nodup nd)
        (by rw [List.length_erase_of_mem m];omega) (by omega)
    | zero =>
      cases l with
      | zero =>
        rw [← uniform,show 8^0=1 by decide,Nat.one_mul,show ws.length*casesN (ws.length-1) n=(draw ws (n+1)).length from (number ws (n+1)).symm]
        exact sub.length_le
      | succ l =>
        have low : count ws (·∈S)≤S.length :=
          cardMap (f:=id) (sub.nodup nd) S (fun _ m => (sel.mp m).2) (fun _ _ _ _ e => e)
        let k := casesN (ws.length-1) n
        have e : 8^l * total ws (fun x => count (draw (ws.erase x) n)
            (fun u => missed S 0 (l+1) (x::u))) ≤ k*count ws (·∈S) := by
          rw [← flags,← scale,← scale]
          apply mon
          intro x m
          by_cases h : x∈S
          · have t := ih (i:=0) (l:=l) (ws:=ws.erase x) (List.erase_sublist.nodup nd)
              (by rw [List.length_erase_of_mem m];omega) (by omega)
            rw [List.length_erase_of_mem m] at t
            unfold missed at t
            simpa [missed,List.cons_subset,flag,k,h] using t
          simp [missed,List.cons_subset,h,flag,count,select]
          have f : ∀ z : List (List W), z.filter (fun _ => false)=[] := by
            intro z;induction z with
            | nil => rfl
            | cons a z ih => simp [ih]
          rw [f];simp
        rw [Nat.pow_succ',Nat.mul_assoc]
        apply Nat.le_trans (Nat.mul_le_mul_left 8 e)
        rw [Nat.mul_comm k,← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ (by omega)
end Bridge.Clean.Probability
