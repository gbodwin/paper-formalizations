import VFTEmulators.FloodCross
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

theorem stemIn (h : 0 < tag (y i) e) (ne : e ≠ v) : e ∈ stem i := by
  cases e <;> simp [tag,stem,Ay,Ty] at h ne ⊢ <;> grind
theorem few (h : cleanY R i) :
    Force R (y i) v (stem i) := by
  have sz : (stem i).card ≤ ff := by
    apply (card_union_le ..).trans;rw [aysz,tysz];exact le_rfl
  have first (b : V) (p : s(y i,b) ∈ prior R s(y i,v)) :=
    stemIn (old R p).1 (earlier p)
  refine ⟨sz,by simp [stem,Ay,Ty],by simp [stem,Ay,Ty],?_⟩
  apply (finitePrice ..).trans_le
  apply le_dist
  intro c1 p
  cases p with
  | cons _ g rest =>
    rcases connected g.2 with m|⟨b1,hit,g1,g2⟩|⟨b1,b2,hit,g1,g2,g3⟩
    · exact (rest.start (first _ m)).elim
    · exact (noHit h.1 (shortIn (first _ g1) (old R g2).1) hit).elim
    exact (noHit h.2 (longIn (first _ g1) (old R g2).1 (old R g3).1) hit).elim

variable (o : Room c) (ok : Calm R)
include o ok
theorem noLaterHit (yes : s(x n,y i) ∈ H R s(u,v)) : s(y i,v) ∉ H R s(u,v) := by
  obtain ⟨l,eq,cnt,hit⟩ := fromLeft ok yes rfl
  obtain rfl := Node.y.inj eq
  have safe := ok.alone _ cnt
  have no := suppress o ok safe hit
  have first (b : V) (p : s(y i,b) ∈ prior R s(u,v)) : b ∈ stem i := by
    apply stemIn (old R p).1
    rintro rfl
    exact no ((prior_mem R).mp p).1
  intro g
  rcases connected g with m|⟨b1,h,g1,g2⟩|⟨b1,b2,h,g1,g2,g3⟩
  · exact no ((prior_mem R).mp m).1
  · rcases mem_union.mp (first b1 g1) with t1|t1
    · exact noHit safe.1 (mem_image.mpr ⟨_,t1,rfl⟩) h
    obtain ⟨_,_,rfl⟩ := mem_image.mp t1
    exact lt_irrefl 0 (old R g2).1
  exact noHit safe.2 (mem_filter.mpr ⟨longIn (first b1 g1) (old R g2).1
    (old R g3).1,by simp [three,X]⟩) h

end
end VFTEmulators.Overflow
