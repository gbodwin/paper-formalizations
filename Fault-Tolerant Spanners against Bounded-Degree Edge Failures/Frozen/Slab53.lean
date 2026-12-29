prelude
import Budget53
namespace Grow53
open JointCover Host Fabric Balls
variable {V E : Type} [DecidableEq V] {U vs : List V} {b r : Nat}

instance reach (p : E → V × V) (G : List E) (j : Nat) (z : V × V) :
    Decidable (AtMost p G j z) :=
  match h : Waves.path p G j z with
  | some w => isTrue ⟨w,Waves.sound h⟩
  | none => isFalse (Waves.complete h)

def scan (l : List V) (p : V → Prop) [DecidablePred p] := l.filter fun v => decide (p v)

omit [DecidableEq V] in
theorem scan_eq (l : List V) (p : V → Prop) [DecidablePred p] : scan l p = Balls.pick l p := by
  apply List.filter_congr
  intro v _
  simp

def seek (a : Nat → Nat) (b r : Nat) :=
  ((List.range r).find? fun i => decide (a (i+1) ≤ a i * b)).getD 0

theorem seek_ok {a : Nat → Nat} (h : ∃ i, i < r ∧ a (i+1) ≤ a i * b) :
    seek a b r < r ∧ a (seek a b r+1) ≤ a (seek a b r)*b := by
  unfold seek
  cases e : (List.range r).find? (fun i => decide (a (i+1) ≤ a i * b)) with
  | some i =>
    have h' := List.find?_some e
    exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some e),of_decide_eq_true h'⟩
  | none =>
    obtain ⟨i,hi,hh⟩ := h
    have := List.find?_eq_none.mp e i (List.mem_range.mpr hi)
    simp [hh] at this

def slab (phys : E → V × V) (G : List E) (vs U : List V) (x : V) (b r : Nat) :=
  let P := fun (i : Nat) (v : V) => AtMost phys G (2*i) (x,v)
  let a := fun i => (scan U (P i)).length
  let i := seek a b r
  let outer := scan U (P (i+1))
  let tail := scan U (fun v => ¬P (i+1) v)
  let shell := scan outer (fun v => ¬P i v)
  let c := scan vs (fun y => ∃ z ∈ U, P i z ∧ AtMost phys G 1 (z,y))
  (c,shell,tail)

theorem slab_ok (phys : E → V × V) (G : List E) (hv : ∀ v, v ∈ vs) (hu : vs.Nodup)
    (hr : 0 < r) (x : V) (hx : x ∈ U) (hs : U.length ≤ b^r) :
    ∃ c shell tail : List V, slab phys G vs U x b r = (c,shell,tail) ∧ Short phys G (4*r) c ∧ tail.length < U.length ∧
      (shell.length + tail.length)*b ≤ U.length*(b-1) + tail.length ∧
      (∀ x ∈ U, x ∈ shell ∨ x ∈ tail ∨ Covers phys G [c] x) ∧
      (∀ y ∈ c, ∃ x ∈ U, AtMost phys G 1 (x,y)) ∧
      tail ⊆ U ∧ (∀ y ∈ c, ∀ z ∈ tail, ¬AtMost phys G 1 (z,y)) := by
  let P := fun (i : Nat) (v : V) => AtMost phys G (2*i) (x,v)
  let a := fun i => (pick U (P i)).length
  have hx' (i : Nat) : x ∈ pick U (P i) := pick_iff.mpr ⟨hx,stay _ _ _ _⟩
  have hg0 := growth a hr (List.length_pos_of_mem (hx' 0))
    (Nat.le_trans (pick_le _) hs)
  let i := seek a b r
  obtain ⟨hi,hg⟩ := seek_ok hg0
  let outer := pick U (P (i+1))
  let tail := pick U (fun v => ¬P (i+1) v)
  let shell := pick outer (fun v => ¬P i v)
  let c := pick vs (fun y => ∃ z ∈ U, P i z ∧ AtMost phys G 1 (z,y))
  have hcard : outer.length + tail.length = U.length := partition U _
  have hpos : 0 < outer.length := List.length_pos_of_mem (hx' (i+1))
  have hne : x ∈ c := pick_iff.mpr ⟨hv _,x,hx,stay _ _ _ _,stay _ _ _ _⟩
  have reach : ∀ y ∈ c, AtMost phys G (2*i+1) (x,y) := by
    intro y hy
    obtain ⟨_,z,_,hz,hzy⟩ := pick_iff.mp hy
    exact chain hz hzy (Nat.le_refl _)
  refine ⟨c,shell,tail,?_,⟨hu.filter _,List.length_pos_of_mem hne,?_⟩,by omega,?_,?_,?_,?_,?_⟩
  · unfold slab
    simp only [scan_eq]
    rfl
  · intro y hy z hz
    exact chain (rev (reach _ hy)) (reach _ hz) (by omega)
  · have hpart : (pick outer (P i)).length + shell.length = outer.length := partition outer _
    have he : pick outer (P i) = pick U (P i) := by
      classical
      unfold outer pick
      rw [List.filter_filter]
      apply List.filter_congr
      intro v _
      by_cases h : P i v
      · have h' : P (i+1) v := enlarge (fun _ ha => ha) (by omega) h
        simp [h,h']
      · simp [h]
    rw [he] at hpart
    change a i + shell.length = outer.length at hpart
    change outer.length ≤ a i*b at hg
    have eq : U.length = a i + (shell.length + tail.length) := by omega
    have hh := congrArg (fun z => z*b) eq
    simp only [Nat.add_mul] at hh
    rw [Nat.mul_sub_left_distrib,Nat.mul_one,Nat.add_mul]
    omega
  · intro v h
    by_cases ha : P i v
    · exact .inr (.inr ⟨c,by simp,fun y hy => pick_iff.mpr ⟨hv _,v,h,ha,hy⟩⟩)
    by_cases ho : P (i+1) v
    · exact .inl (pick_iff.mpr ⟨pick_iff.mpr ⟨h,ho⟩,ha⟩)
    · exact .inr (.inl (pick_iff.mpr ⟨h,ho⟩))
  · intro y hy
    obtain ⟨_,z,hz,_,hd⟩ := pick_iff.mp hy
    exact ⟨z,hz,hd⟩
  · exact fun _ h => (pick_iff.mp h).1
  · intro y hy z hz hd
    apply (pick_iff.mp hz).2
    exact chain (reach y hy) (rev hd) (by omega)

end Grow53
