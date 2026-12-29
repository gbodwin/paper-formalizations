import VFTEmulators.FloodWall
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
variable {R : Bag c} {k : K c} {j : J c} {i n : I c} {b e : Node c}

def arms (i : I c) : Fin c.h ⊕ L c → Finset V
 | .inl j1 => {a (i.1,j1)}
 | .inr l => {t i l,r l}
def backups (i : I c) (n1 : Fin c.f) :=
  arms i (finSumFinEquiv.symm n1)
theorem separate (i : I c) : Pairwise (fun b e => Disjoint (backups i b) (backups i e)) := by
  have aux : Pairwise (fun b e => Disjoint (arms i b) (arms i e)) := by
    intro b1 e1 ne
    cases b1 <;> cases e1 <;> simp [arms] at ne ⊢ <;> grind
  exact fun _ _ h => aux (finSumFinEquiv.symm.injective.ne h)

local notation "U" => (33/32 : ℝ≥0∞)
theorem same (a1 : ℕ) (h : a1 ≤ 9) : price a1 ≤ U := by
  unfold price
  rw [ite_eq_left (show a1 < 10 by omega)]
  split
  · by_contra! l
    have q := mul_le_mul' l.le (le_refl (32 : ℝ≥0∞))
    rw [ENNReal.div_mul_cancel (by norm_num) (by norm_num)] at q
    norm_num at q
  exact le_rfl
theorem leg (i : I c) (h : s(b,e) ∈ span R) (lt : tag b e < 9) :
    Reject.link (input c) (H R s(y i,v)) costW U b e := by
  have g := ((rule R _).mp h).1
  have ne := simple _ _ g
  exact ⟨⟨ne,g⟩,⟨ne,mem_union_left _ (mem_filter.mpr ⟨h,sooner lt⟩)⟩,same _ lt.le⟩
variable (o : Room c) (ok : Calm R)
include o ok
theorem legsReady (sf : safeY R i) (m : Fin c.f) :
    Reject.route (input c) (H R s(y i,v)) costW U (y i) v (backups i m) := by
  unfold backups
  cases finSumFinEquiv.symm m with
  | inl b1 =>
    refine Or.inl ⟨_,rfl,leg _ ?_ (by simp [tag]),leg _ ?_ (by simp [tag])⟩
    · exact (accept R ..).mpr ⟨by simp [tag],_,yArm o ok i _ rfl sf⟩
    rw [Sym2.eq_swap]
    exact (accept R ..).mpr ⟨by simp [tag],_,vArm o ok _⟩
  | inr l =>
    refine Or.inr ⟨_,_,rfl,leg _ ?_ (by simp [tag]),leg _ (tr i l) (by simp [tag]),
      leg _ (vr l) (by simp [tag])⟩
    rw [Sym2.eq_swap]
    exact ty o ok i l sf

theorem suppress (sf : safeY R i) (hit : s(y i,x n) ∈ H R s(y i,v)) :
    s(y i,v) ∉ span R := by
  have allow (m : Fin c.f) : x n ∉ backups i m ∧ z ∉ backups i m := by
    unfold backups
    cases finSumFinEquiv.symm m <;> simp [arms]
  have clear := Reject.suppressHit (backups i) (separate i) (legsReady o ok sf) allow
    rfl ⟨by simp,(mem ..).mpr (by simp [tag])⟩ ⟨by simp,hit⟩
    ⟨⟨by simp,(mem ..).mpr (by simp [tag])⟩,⟨by simp,xz o ok n _ (sooner
      (by change 5 < 9;decide))⟩,le_rfl⟩ (leg i vz (by simp [tag])) le_rfl le_rfl
  intro g
  obtain ⟨_,F,sz,hy,hv,h⟩ := (accept R ..).mp g
  exact h.not_ge (clear F sz hy hv)

end
end VFTEmulators.Overflow
