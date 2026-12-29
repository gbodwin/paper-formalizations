import VFTEmulators.FloodRate
namespace VFTEmulators.Overflow
open Finset
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 800000
open Node
variable {c : Spec}
local notation "V" => Node c
local notation "D" => c.d
local notation "ff" => c.f
open VFTEmulators.Gadget (Coin legs mix draws agree bonus chooseFaults)
variable {hd : 0 < c.d} {p q r : ℕ} {P Q : Bag c → Prop}
local notation "N" => Fintype.card (Tape c)
open Gadget (depth cutCount)
variable {B C : Bag c} {n w₀ : ℕ}

def avoid (B C : Bag c) (R : Bag c) := 0 < count R B → count R C = 0
theorem risk.pair (hd : 0 < D) (h : homo B (D^2)) (k : homo C n)
    (w : n*w₀ = D^2) (dis : Disjoint (dirs B) (dirs C))
    (budget : 2*B.card*(2*C.card)*w₀ ≤ D^2*p) : risk hd p (avoid B C) := by
  let S := dirs B ×ˢ dirs C
  let hit := fun (i : Slot c × Slot c) (t1 : Tape c) =>
    Reject.actual hd rank t1 i.1 ∧ Reject.actual hd rank t1 i.2
  have law : ∀ i ∈ S, (D^2*D^2)*cutCount (hit i) ≤ w₀*N := by
    rintro ⟨a,b⟩ m
    obtain ⟨ma,mb⟩ := mem_product.mp m
    have ne := disjoint_left.mp dis ma
    have eq := Reject.slice hd rank b (fun t1 => Reject.actual hd rank t1 a)
      (fun _ _ e => propext (e a (by rintro rfl;contradiction)))
    rw [k.dirs' _ mb] at eq
    have one := singleCount hd a
    rw [h.dirs' _ ma] at one
    change (D^2*D^2)*cutCount (fun t1 => Reject.actual hd rank t1 a ∧ Reject.actual hd rank t1 b) ≤ _
    rw [show D^2*D^2 = w₀*(D^2*n) by rw [← w];ring, mul_assoc,mul_assoc,eq,one]
  have sub : fail hd (avoid B C) ⊆ S.biUnion (fun i => @Finset.filter _ (hit i) (fun _ => Classical.propDecidable _) univ) := by
    intro t1 m
    have a := outside t1 m
    unfold avoid at a
    push Not at a
    obtain ⟨i,mi,hi⟩ := openedDir a.1
    obtain ⟨j,mj,hj⟩ := openedDir (Nat.pos_of_ne_zero a.2)
    exact mem_biUnion.mpr ⟨(i,j),mem_product.mpr ⟨mi,mj⟩,
      (@mem_filter _ (hit (i,j)) (fun _ => Classical.propDecidable _) _ _).mpr ⟨mem_univ _,(memDraw _ _).mp hi,(memDraw _ _).mp hj⟩⟩
  unfold risk
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=2) hd)
  rw [← mul_assoc]
  apply (Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le)).trans
  rw [mul_sum]
  have a := sum_le_sum law
  rw [sum_const,smul_eq_mul,← mul_assoc] at a
  apply a.trans
  rw [← mul_assoc]
  apply Nat.mul_le_mul_right
  apply le_trans _ budget
  unfold S;rw [card_product]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (dirSize _) (dirSize _))

end
end VFTEmulators.Overflow
