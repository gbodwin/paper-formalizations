prelude
import RenameEdges
namespace Sharp
open JointCover LocalGraph TraceBound Fabric
variable {n r m : Nat} {s : List (V n)} {F : V n → V r}

def other (s : List (V n)) := (vs n).filter (fun x => decide (x ∉ s))
theorem outside (x : V n) : x ∈ other s ↔ x ∉ s := by simp [other]

theorem split_mass (nd' : s.Nodup) (w : V n → Nat) :
    mass (vs n) w = mass s w + mass (other s) w := by
  have hd : (s ++ other s).Nodup := by
    have ha : (other s).Nodup := (nd n).filter _
    exact List.nodup_append.mpr ⟨nd',ha,fun x hx y hy he => (outside y).mp hy (he ▸ hx)⟩
  rw [← appMass]
  apply Nat.le_antisymm
  · have h := JointCover.charge (used := vs n) (links := s ++ other s)
      (fun x _ => by by_cases hh : x ∈ s <;> simp [outside,hh]) (oneHit (nd _)) w
    rwa [Nat.mul_one] at h
  · have h := JointCover.charge (fun x (_ : x ∈ s ++ other s) => mem x) (oneHit hd) w
    rwa [Nat.mul_one] at h

theorem split_len (h : s.Nodup) : s.length + (other s).length = n := by
  simpa [mconst] using (split_mass h (fun _ => 1)).symm

theorem branch {P Q b : Nat} (hp : 0 < b) (hb : n ≤ b*m) (hr : s.length+2*m ≤ r)
    (hm : 0 < m) (nd' : s.Nodup) (i : inj s F) (u : V n → Nat) (v : V r → Nat)
    (ho : ∀ x ∈ s, u x * P ≤ v (F x)*Q)
    (hf : ∀ x ∉ s, ∀ y ∉ s.map F, u x*(P*b) ≤ v y*(Q*2)) :
    mass (vs n) u * P ≤ mass (vs r) v * Q := by
  have hd : (s.map F).Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp_of_mem (R := fun a b => a ≠ b) (fun ha hb ne eq => ne (i _ ha _ hb eq)) nd'
  rw [split_mass nd',split_mass hd,Nat.add_mul,Nat.add_mul,mapMass]
  apply Nat.add_le_add
  · rw [← mscale,← mscale]
    exact mono ho
  · have hh (x) (hx : x ∈ other s) :
        u x*P*(2*m*b) ≤ mass (other (s.map F)) v * (Q*2) := by
      have l := split_len hd
      rw [List.length_map] at l
      have he := mono (xs := other (s.map F))
        (fun y hy => hf x ((outside _).mp hx) y ((outside _).mp hy))
      rw [mconst,mscale] at he
      apply Nat.le_trans _ he
      rw [show u x*P*(2*m*b) = 2*m*(u x*(P*b)) by ac_rfl]
      exact Nat.mul_le_mul_right _ (by omega)
    have hc := mono hh
    rw [mscale,mscale,mconst] at hc
    have hn := split_len nd'
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) hm)
      hp)
    apply Nat.le_trans hc
    apply Nat.le_trans (Nat.mul_le_mul_right _ (show (other s).length ≤ b*m by omega))
    exact Nat.le_of_eq (by ac_rfl)
end Sharp
