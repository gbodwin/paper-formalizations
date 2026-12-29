import VFTEmulators.FloodLegs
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

def markW (G : Graph V) (k : K c) (j : J c) :=
  (Ws c).erase (w k) ∪ (As c).erase (a j) ∪ (X c ∩ nb G (a j)) ∪
    (Ya j ∩ nb G (w k)) ∪ (Ya j ∩ (X c).biUnion (nb G))
def mid (R : Bag c) (k : K c) (j : J c) := markW (H R s(w k,a j)) k j
def zone (j : J c) : Finset V := insert (a j) (Ya j)
variable {R : Bag c} {k : K c} {j : J c} {i n : I c} {b e : Node c}
def early (b e : V) := 0 < tag b e ∧ tag b e ≤ 2
theorem earlyRev (h : early b e) : early e b := by unfold early at *;rwa [flip]
theorem e1 (h : s(b,e) ∈ prior R s(w k,a j)) : early b e := old R h
theorem fromX (h : early (x i) e) : ∃ l, e = w l := by cases e <;> simp [early,tag] at h ⊢
theorem fromY (h : early (y i) e) : ∃ j, e = a j ∧ i.1 = j.1 := by
  cases e <;> simp [early,tag] at h ⊢ <;> grind
theorem fromW (h : early (w k) e) : (∃ n, e = x n) ∨ (∃ j, e = a j) := by
  cases e <;> simp [early,tag] at h ⊢
theorem fromA (h : early (a j) e) : (∃ n, e = y n ∧ n.1 = j.1) ∨ (∃ k, e = w k) := by
  cases e <;> simp [early,tag] at h ⊢;grind

theorem crossOld (h : s(y i,x n) ∈ H R s(w k,a j)) : ∃ l, ∃ q : J c,
    i.1 = q.1 ∧ opened R (three (y i) (a q) (w l) (x n)) := by
  rcases connected h with g|⟨m,_,g,h1⟩|⟨m,b1,hit,g,_,h2⟩
  · have := fromY (e1 g);simp at this
  · obtain ⟨_,rfl,_⟩ := fromY (e1 g)
    obtain ⟨_,e⟩ := fromX (earlyRev (e1 h1))
    contradiction
  obtain ⟨q,rfl,eq⟩ := fromY (e1 g)
  obtain ⟨l,rfl⟩ := fromX (earlyRev (e1 h2))
  exact ⟨l,q,eq,hit⟩
theorem leftOld (h : s(a j,x n) ∈ H R s(w k,a j)) :
    x n ∈ issue R (short (a j) (Ws c)) := by
  rcases connected h with g|⟨m,hit,g,h1⟩|⟨m,b1,_,g,h1,h2⟩
  · have := fromX (earlyRev (e1 g));simp at this
  · obtain ⟨l,rfl⟩ := fromX (earlyRev (e1 h1))
    exact mem_image.mpr ⟨two (a j) (w l) (x n),mem_filter.mpr
      ⟨shortIn (by simp [Ws]) (e1 h1).1,hit⟩,rfl⟩
  obtain ⟨l,rfl⟩ := fromX (earlyRev (e1 h2))
  have m1 := fromW (earlyRev (e1 h1))
  rcases fromA (e1 g) with ⟨n1,rfl,_⟩|⟨l1,rfl⟩ <;> simp at m1
theorem rightOld (h : s(w k,y i) ∈ H R s(w k,a j)) :
    y i ∈ issue R (short (w k) (As c)) := by
  rcases connected h with g|⟨m,hit,g,h1⟩|⟨m,b1,_,g,h1,h2⟩
  · have := fromY (earlyRev (e1 g));simp at this
  · obtain ⟨l,rfl,_⟩ := fromY (earlyRev (e1 h1))
    exact mem_image.mpr ⟨two (w k) (a l) (y i),mem_filter.mpr
      ⟨shortIn (by simp [As]) (e1 h1).1,hit⟩,rfl⟩
  obtain ⟨l,rfl,_⟩ := fromY (earlyRev (e1 h2))
  have m1 := fromA (earlyRev (e1 h1))
  rcases fromW (e1 g) with ⟨n1,rfl⟩|⟨l1,rfl⟩ <;> simp at m1

end
end VFTEmulators.Overflow
