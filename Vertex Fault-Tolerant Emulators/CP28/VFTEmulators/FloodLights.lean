import VFTEmulators.FloodClean
import VFTEmulators.FloodTail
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

variable (hd : 0 < c.d) (o : Room c)
include o hd
theorem risk.beam (b : V) {A : Finset V} (h : A.card ≤ 2*ff)
    (s : (short b A).card ≤ 2*c.p*D) : risk hd 4 (fun R => light R b A) := by
  have k : 16*ff^2*D ≤ 2*c.p*D^2 := by
    have a := space o (by decide : 2 < 20)
    have b1 := o.large
    apply le_trans (b := D*D)
    · exact Nat.mul_le_mul_right _ (by omega)
    rw [← pow_two]
    exact Nat.le_mul_of_pos_left _ (by omega)
  exact (risk.low hd o hd (homo.short _ _) s).both
    (risk.low hd o (Nat.pow_pos hd) (homo.long b A) ((longDeck o _ h).trans k))
theorem risk.blunt (b : V) {A : Finset V} (h : A.card ≤ c.p) :
    risk hd 2 (fun R => count R (short b A) ≤ 15*c.p) := by
  apply risk.low hd o hd (homo.short _ _)
  exact ((shortBound b A (fun j _ => degrees o j)).trans
    (Nat.mul_le_mul_right _ h)).trans_eq (by ring)
theorem risk.grouped (j : J c) :
    risk hd 2 (fun R => count R (group j) ≤ 15*c.p) := by
  apply risk.low hd o (Nat.pow_pos hd) (homo.group _)
  apply (groupBound _).trans
  have h : c.h*c.m ≤ 2*D := by have := o.group;omega
  exact (show c.m*(c.h*(c.p*D)) = c.h*c.m*(c.p*D) by ring).le.trans
    ((Nat.mul_le_mul_right _ h).trans_eq (by ring))

theorem risk.first :
    risk hd (D*4+D*4+D*(c.q*4)+4+c.p*2+c.g*c.h*2+c.g*c.h*2)
      (fun R => (∀ i, light R (x i) (near (x i))) ∧
        (∀ i, light R (y i) (stem i)) ∧ (∀ i l, light R (t i l) (near (t i l))) ∧
        light R v (As c) ∧ (∀ k, count R (short (w k) (As c)) ≤ 15*c.p) ∧
        (∀ j, count R (short (a j) (Ws c)) ≤ 15*c.p) ∧
        (∀ j, count R (group j) ≤ 15*c.p)) := by
  have hp := o.large; have hf := o.fval
  have a := risk.all (fun i => risk.beam hd o (x i) (xFan o i) (xDeck o i))
  have b := risk.all (fun i => risk.beam hd o (y i)
    (show (stem i).card ≤ 2*ff by have := stemSize i;omega)
    ((yFew o i).trans (Nat.le_mul_of_pos_left _ (by omega))))
  have e := risk.all (fun i => risk.all (fun l => risk.beam hd o (t i l)
    (show (near (t i l)).card ≤ 2*ff by rw [tSize];omega) (by
      apply (shortBound _ _ (fun j _ => degrees o j)).trans
      rw [tSize];nlinarith only [Nat.mul_le_mul_right D hp,Nat.zero_le D])))
  have ag := (asz c).le.trans o.ag
  have g := risk.beam hd o v (show (As c).card ≤ 2*ff by omega) (by
    exact ((shortBound _ _ (fun j _ => degrees o j)).trans
      (Nat.mul_le_mul_right _ ag)).trans_eq (by ring))
  have f1 := risk.all (fun k => risk.blunt hd o (w k) ag)
  have j1 := risk.all (fun j => risk.blunt hd o (Node.a j) (wsz c).le)
  have j2 := risk.all (risk.grouped hd o)
  have ans := a.both (b.both (e.both (g.both (f1.both (j1.both j2)))))
  simp only [I,L,K,J,Fintype.card_prod,Fintype.card_fin,← add_assoc] at ans
  exact ans

end
end VFTEmulators.Overflow
