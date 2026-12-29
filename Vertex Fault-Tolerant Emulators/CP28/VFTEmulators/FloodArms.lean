import VFTEmulators.FloodIsolation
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
theorem lightSub {P Q : Finset V} {b : V} (h : P ⊆ Q) (l : light R b Q) :
    light R b P := by
  constructor
  · apply le_trans _ l.1
    exact card_le_card (filter_subset_filter _ (biUnion_subset_biUnion_of_subset_left _ h))
  apply le_trans _ l.2
  exact card_le_card (filter_subset_filter _ (biUnion_subset_biUnion_of_subset_left _ h))

theorem safeClean {i : I c} (m : cleanY R i) : safeY R i := by
  constructor
  · apply Nat.eq_zero_of_le_zero
    apply le_trans _ m.1.le
    apply card_le_card
    apply filter_subset_filter
    intro b h
    obtain ⟨j,mj,rfl⟩ := mem_image.mp h
    apply shortIn (mem_union_left _ mj)
    obtain ⟨_,_,rfl⟩ := mem_image.mp mj
    exact Nat.zero_lt_succ _
  exact Nat.eq_zero_of_le_zero ((card_le_card (filter_subset_filter _
    (filter_subset _ _))).trans m.2.le)

theorem xFirst (i : I c) (b e : V) (h : s(x i,b) ∈ prior R s(x i,e)) :
    b ∈ near (x i) := nearMem (old R h).1

include o ok
theorem xArm (i : I c) (e : V) (g : 0 < tag (x i) e) (m : cleanX R i) :
    Force R (x i) e (nb (H R s(x i,e)) (x i)) := by
  apply noDirect o (near (x i)) _ (fun b h => xFirst i b e h)
    (ok.xlo i) (simple _ _ ((mem ..).mpr g))
  · intro j h adj
    cases e <;> simp [tag] at g <;> cases j <;> simp [near,Ws,tag] at h adj
  · exact fun j h b m1 m2 => noHit m (longIn h m1 m2)
  apply (card_union_le (Ws c) {z,u}).trans
  simp;have := o.large;omega

theorem yArm (i : I c) (j : J c) (eq : i.1 = j.1) (m : safeY R i) :
    Force R (y i) (a j) (nb (H R s(y i,a j)) (y i)) := by
  have first (b : V) (h : s(y i,b) ∈ prior R s(y i,a j)) : b ∈ Ay i := by
    have t1 := old R h
    rw [pair,tag,ite_eq_left eq] at t1
    cases b <;> simp [tag,Ay] at t1 ⊢ <;> grind
  have sz : (Ay i).card ≤ 2*c.p := by
    rw [aysz]; have := o.ag
    exact (Nat.le_mul_of_pos_left _ (Fin.pos i.1)).trans (this.trans (by omega))
  apply noDirect o (Ay i) sz first (lightSub subset_union_left (ok.ylo i)) (by simp)
  · intro b mb h
    obtain ⟨_,_,rfl⟩ := mem_image.mp mb
    exact (lt_irrefl 0 h).elim
  intro b mb e h1 h2
  apply noHit m.2
  exact mem_filter.mpr ⟨longIn (mem_union_left _ mb) h1 h2,by simp [three,X]⟩

theorem vArm (j : J c) : Force R v (a j) (nb (H R s(v,a j)) v) := by
  have first (b : V) (h : s(v,b) ∈ prior R s(v,a j)) : b ∈ As c := by
    have t1 := old R h
    rw [pair] at t1
    cases b <;> simp [tag,As] at t1 ⊢
  apply noDirect o (As c) (by rw [asz];have := o.ag;omega) first (ok.vlo) (by simp)
  · intro b mb h
    obtain ⟨_,_,rfl⟩ := mem_image.mp mb
    exact (lt_irrefl 0 h).elim
  intro b mb e h1 _
  apply noMid ok (by simp [hubs]) (by simp [hubs,mb]) _ (by simp [hubs,As])
  obtain ⟨_,_,rfl⟩ := mem_image.mp mb
  cases e <;> simp [tag,active,hubs,Ws,Y] at h1 ⊢

end
end VFTEmulators.Overflow
