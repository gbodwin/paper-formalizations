import VFTEmulators.FloodPolicy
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

theorem avoidX {p : V} (h : cleanX R n) (g : p ∈ nb (H R s(x n,b)) (x n)) :
    (0 < tag (x n) p ∧ tag (x n) p ≤ tag (x n) b) ∨
    ∃ m, opened R (two (x n) m p) ∧ 0 < tag (x n) m ∧
      0 < tag m p ∧ tag m p ≤ tag (x n) b := by
  rcases connected (neighbors.mp g).2 with m|⟨m,t1,m1,m2⟩|⟨m,l,h1,m1,m2,m3⟩
  · exact .inl (old R m)
  · exact .inr ⟨m,t1,(old R m1).1,old R m2⟩
  exact (noHit h (longIn (nearMem (old R m1).1) (old R m2).1 (old R m3).1) h1).elim
theorem avoidY (h : cleanY R i) (eq : i.1 = j.1)
    (g : e ∈ nb (H R s(y i,a j)) (y i)) : 0 < tag (y i) e := by
  have sub (b : V) (t1 : s(y i,b) ∈ prior R s(y i,a j)) : b ∈ stem i := by
    apply stemIn (old R t1).1
    rintro rfl
    have q := old R t1;simp [pair,tag,eq] at q
  rcases connected (neighbors.mp g).2 with m|⟨m,t1,m1,m2⟩|⟨m,l,h1,m1,m2,m3⟩
  · exact (old R m).1
  · exact (noHit h.1 (shortIn (sub _ m1) (old R m2).1) t1).elim
  exact (noHit h.2 (longIn (sub _ m1) (old R m2).1 (old R m3).1) h1).elim

theorem inSpan {T : Finset V} (g : Force R b e T) (m : 0 < tag b e) : Adj (span R) b e :=
  ⟨simple b e ((mem ..).mpr m),(accept R ..).mpr ⟨m,_,g⟩⟩
variable (o : Room c) (ok : Calm R)
include o ok
theorem beforeTriple (xn : cleanX R n) (yi : cleanY R i) (eq : i.1 = j.1)
    (outX : x n ∉ excluded R) (outY : y i ∉ excluded R) (k : K c) :
    Reject.triple (view R) (x n) (w k) (a j) (y i) := by
  have x1 := xArm o ok n (w k) (by simp [tag]) xn
  have y1 := yArm o ok i j eq (safeClean yi)
  have wall1 := wall o ok k j
  refine ⟨inSpan x1 (by simp [tag]),inSpan wall1 (by simp [tag]),
    (inSpan y1 (by simp [tag,eq])).rev,sooner (by change 1 < 2;decide),
    sooner (by change tag (a j) (y i) < 2;simp [tag,eq]),?_,?_⟩
  · simp [view]
  intro e1 h
  change Disjoint {x n,w k,a j,y i} (chosen R e1)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · rw [preferred x1 rfl]
    simp only [disjoint_insert_left,disjoint_singleton_left]
    refine ⟨x1.2.1,x1.2.2.1,?_,?_⟩
    all_goals
      intro g
      rcases avoidX xn g with z1|⟨m,_,z1,z2⟩
      · simp [tag] at z1
      cases m <;> simp [tag] at z1 z2
  · rw [preferred wall1 rfl]
    have sub : mid R k j ⊆ excluded R := fun _ m =>
      mem_biUnion.mpr ⟨k,mem_univ _,mem_biUnion.mpr ⟨j,mem_univ _,m⟩⟩
    exact disjoint_insert_left.mpr ⟨fun m => outX (sub m),disjoint_insert_left.mpr
      ⟨wall1.2.1,disjoint_insert_left.mpr ⟨wall1.2.2.1,disjoint_singleton_left.mpr
      (fun m => outY (sub m))⟩⟩⟩
  rw [Sym2.eq_swap (a := a j),preferred y1 rfl]
  simp only [disjoint_insert_left,disjoint_singleton_left]
  exact ⟨fun g => lt_irrefl 0 (avoidY yi eq g),fun g => lt_irrefl 0 (avoidY yi eq g),
    y1.2.2.1,y1.2.1⟩

end
end VFTEmulators.Overflow
