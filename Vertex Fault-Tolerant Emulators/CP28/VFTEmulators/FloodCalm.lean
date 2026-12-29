import VFTEmulators.FloodSlots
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

def minor (i : I c) := (long (y i) (stem i)).filter fun t1 => t1.2.1 ∉ X c
def cleanX (R : Bag c) (i : I c) := count R (long (x i) (near (x i))) = 0
def cleanY (R : Bag c) (i : I c) := count R (short (y i) (stem i)) = 0 ∧
  count R (long (y i) (stem i)) = 0
def safeY (R : Bag c) (i : I c) := count R (directV i) = 0 ∧ count R (minor i) = 0
def light (R : Bag c) (b : V) (B : Finset V) :=
  count R (short b B) ≤ 15*c.p ∧ count R (long b B) ≤ 15*c.p

structure Calm (R : Bag c) : Prop where
  xlo : ∀ i, light R (x i) (near (x i))
  ylo : ∀ i, light R (y i) (stem i)
  tlo : ∀ i l, light R (t i l) (near (t i l))
  vlo : light R v (As c)
  mw : ∀ k, count R (short (w k) (As c)) ≤ 15*c.p
  ma : ∀ j, count R (short (a j) (Ws c)) ≤ 15*c.p
  mg : ∀ j, count R (group j) ≤ 15*c.p
  rare : count R (hazard c) = 0
  nx : 4*(univ.filter fun i => ¬ cleanX R i).card ≤ D
  ny : 4*(univ.filter fun i => ¬ cleanY R i).card ≤ D
  alone : ∀ i, 0 < count R (cross i) → safeY R i
  off : ∀ i ∈ Reject.shortWords (X c) z v ∪ Reject.longWords (X c) (Y c) z v, i ∉ R

variable {R P : Bag c}
theorem noHit {b : Slot c} (sz : count R P = 0) (m : b ∈ P) : ¬opened R b := by
  intro a
  have z1 : 0 < count R P := card_pos.mpr ⟨b,mem_filter.mpr ⟨m,a⟩⟩
  omega
theorem more {b : Slot c} (a : opened R b) (m : b ∈ P) : 0 < count R P :=
  card_pos.mpr ⟨b,mem_filter.mpr ⟨m,a⟩⟩

variable {b e i j : Node c} {B : Finset (Node c)}
theorem shortIn (h : i ∈ B) (g : 0 < tag i e) : two b i e ∈ short b B :=
  mem_biUnion.mpr ⟨i,h,mem_image.mpr ⟨e,nearMem g,rfl⟩⟩
theorem longIn (h : i ∈ B) (g : 0 < tag i j) (k : 0 < tag j e) :
    three b i j e ∈ long b B :=
  mem_biUnion.mpr ⟨i,h,mem_biUnion.mpr ⟨j,nearMem g,mem_image.mpr ⟨e,nearMem k,rfl⟩⟩⟩
theorem crossIn {l : I c} {a1 : J c} (eq : l.1 = a1.1) (k : K c) (n : I c) :
    three (y l) (a a1) (w k) (x n) ∈ cross l :=
  mem_biUnion.mpr ⟨_,by simp [Ay,eq],mem_biUnion.mpr
    ⟨_,by simp [Ws],mem_image.mpr ⟨_,by simp [X],rfl⟩⟩⟩
theorem noEnd (ok : Calm R) (hb : b ∈ hubs c) (hi : i ∈ hubs c)
    (hj : j ∈ hubs c) (he : e ∈ active c) : ¬opened R (three b i j e) :=
  noHit ok.rare (mem_biUnion.mpr ⟨(b,i,j,e),by simp [hb,hi,hj,he],mem_insert_self ..⟩)
theorem noMid (ok : Calm R) (hb : b ∈ hubs c) (hi : i ∈ hubs c)
    (hj : j ∈ active c) (he : e ∈ hubs c) : ¬opened R (three b i j e) :=
  noHit ok.rare (mem_biUnion.mpr ⟨(b,i,e,j),by simp [hb,hi,hj,he],
    mem_insert_of_mem (mem_singleton_self _)⟩)
theorem swap3 (h : opened R (three b i j e)) : opened R (three e j i b) :=
  h.symm
theorem connected {a1 : Sym2 V} (h : s(b,e) ∈ H R a1) :
    s(b,e) ∈ prior R a1 ∨
    (∃ m, opened R (two b m e) ∧ s(b,m) ∈ prior R a1 ∧ s(m,e) ∈ prior R a1) ∨
    (∃ m n, opened R (three b m n e) ∧ s(b,m) ∈ prior R a1 ∧
      s(m,n) ∈ prior R a1 ∧ s(n,e) ∈ prior R a1) := by
  rcases mem_union.mp h with g|g
  · exact .inl g
  right
  obtain ⟨⟨d1,d2,m,_|n⟩,m1,eq⟩ := mem_image.mp g
  all_goals
    obtain ⟨win,sub⟩ := mem_filter.mp m1
    simp [Gadget.legs,insert_subset_iff] at sub
    change s(d1,d2) = s(b,e) at eq
    rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl ⟨m,.inl win,sub⟩
  · exact .inl ⟨m,.inr win,by rw [Sym2.eq_swap];exact sub.2,by rw [Sym2.eq_swap];exact sub.1⟩
  · exact .inr ⟨m,n,.inl win,sub⟩
  exact .inr ⟨n,m,.inr win,by rw [Sym2.eq_swap];exact sub.2.2,
    by rw [Sym2.eq_swap];exact sub.2.1,by rw [Sym2.eq_swap];exact sub.1⟩

end
end VFTEmulators.Overflow
