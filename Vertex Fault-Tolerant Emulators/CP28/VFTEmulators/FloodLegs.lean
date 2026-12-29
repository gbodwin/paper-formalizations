import VFTEmulators.FloodArms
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

variable {R : Bag c} (o : Room c) (ok : Calm R)
theorem leaf {b e : V} (neq : b ≠ e)
    (isol : ∀ m, s(b,m) ∈ prior R s(b,e) → False) : s(b,e) ∈ span R ∨ tag b e = 0 := by
  by_cases h : 0 < tag b e
  · left
    have clear (m) : s(b,m) ∉ H R s(b,e) := by
      intro g
      rcases connected g with q|⟨i,_,q,_⟩|⟨i,j,_,q,_⟩ <;> exact isol _ q
    have size : nb (H R s(b,e)) b = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun a q => clear a (neighbors.mp q).2
    exact (accept R ..).mpr ⟨h,_,isolate (by rw [size];simp) neq (clear e)⟩
  exact .inr (by omega)
theorem vz : s(z,v) ∈ span R := by
  apply (leaf (by simp) _).resolve_right (by simp [tag])
  intro m h
  have a1 := old R h; have a2 := earlier h
  rw [pair] at a1
  cases m <;> simp [tag] at a1 a2
theorem vr (l : L c) : s(r l,v) ∈ span R := by
  apply (leaf (by simp) _).resolve_right (by simp [tag])
  intro m h
  have a1 := old R h; have a2 := earlier h
  rw [pair] at a1
  cases m <;> simp [tag] at a1 a2; grind
theorem tr (i : I c) (l : L c) : s(t i l,r l) ∈ span R := by
  apply (leaf (by simp) _).resolve_right (by simp [tag])
  intro m h
  have a1 := old R h; have a2 := earlier h
  rw [pair] at a1
  cases m <;> simp [tag] at a1 a2 <;> grind

include o ok
theorem ty (i : I c) (l : L c) (sf : safeY R i) : s(t i l,y i) ∈ span R := by
  have sz : (near (t i l)).card ≤ 2*c.p := by simp [near];have := o.large;omega
  apply (accept R ..).mpr
  refine ⟨by simp [tag],_,isolate (budget o _ sz
    (fun _ h => nearMem (old R h).1) (ok.tlo i l)) (by simp) ?_⟩
  intro g
  rcases connected g with h|⟨n,_,h,h1⟩|⟨n,m,y1,h,h1,h2⟩
  · exact earlier h rfl
  · have a1 := (old R h).1; have a2 := (old R h1).1
    cases n <;> simp [tag] at a1 a2
  have end1 := old R h2
  rw [pair] at end1
  have a1 : m ∈ stem i := by
    cases m <;> simp [stem,Ay,Ty,tag] at end1 ⊢ <;> grind
  exact noHit sf.2 (mem_filter.mpr ⟨longIn a1
    (by rw [flip];exact (old R h1).1) (by rw [flip];exact (old R h).1),by simp [three,X]⟩)
    (swap3 y1)

theorem xz (i : I c) (e : Sym2 V) (lt : rank s(x i,z) < rank e) : s(x i,z) ∈ H R e := by
  by_cases g : s(x i,z) ∈ H R s(x i,z)
  · have sub : prior R s(x i,z) ⊆ prior R e :=
      fun _ m => mem_filter.mpr ⟨(mem_filter.mp m).1,((mem_filter.mp m).2.trans lt)⟩
    rcases mem_union.mp g with a1|a1
    · exact mem_union_left _ (sub a1)
    obtain ⟨b,h,eq⟩ := mem_image.mp a1
    exact mem_union_right _ (mem_image.mpr
      ⟨b,mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.trans sub⟩,eq⟩)
  have sz : (near (x i)).card ≤ 2*c.p := by
    apply (card_union_le (Ws c) {z,u}).trans
    simp;have := o.large;omega
  exact mem_union_left _ (mem_filter.mpr ⟨(accept R ..).mpr ⟨by simp [tag],_,isolate
    (budget o _ sz (fun _ h => nearMem (old R h).1) (ok.xlo i)) (by simp) g⟩,lt⟩)

end
end VFTEmulators.Overflow
