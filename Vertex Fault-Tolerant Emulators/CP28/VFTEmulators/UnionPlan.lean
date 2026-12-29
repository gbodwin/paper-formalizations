import VFTEmulators.UnionMetric
namespace VFTEmulators.Online.Union
open Finset Priority
noncomputable section
variable {s m d : ℕ} {j k l : Fin s} {r i : Job m} {x y : Node m}

/-- All jobs in an earlier copy precede the next, with the original tie
order inside each copy. -/
def joined (s m : ℕ) : Schedule (Task s m) (Vertex s m) :=
  ⟨fun p => ((p.1,(ends p.2).1),(p.1,(ends p.2).2)),
    fun p => p.1.val*(3*m+7) + time p.2⟩

abbrev Full (s m d : ℕ) := Coins (Task s m) (Vertex s m) d
abbrev Trial (s m d : ℕ) := Global s m × Full s m d

def sectionTape (c : Full s m d) (j : Fin s) : Tape m d :=
  fun p => c ((j,p.1),(j,p.2.1),(j,p.2.2))

def cut (w : Trial s m d) : World s m d := ⟨w.1,sectionTape w.2⟩
def part (w : Trial s m d) (j : Fin s) :=
  ledger (restrict w.1 j) (sectionTape w.2 j)

def priority (σ : Global s m) (p : Task s m) :=
  tag p.1 (Priority.pick (Priority.restrict σ p.1) p.2)

def history (w : Trial s m d) : Schedule.Trace (Task s m) (Vertex s m) :=
  ⟨fun p => take (sectionTape w.2 p.1) p.2,priority w.1⟩

theorem time_bound (r : Job m) : time r < 3*m+7 := by
  cases r <;> simp [time] <;> omega

theorem earlier_block (lt : j < k) (r i : Job m) :
    (joined s m).time (j,r) < (joined s m).time (k,i) := by
  have le := Nat.mul_le_mul_right (3*m+7) (show j.val+1 ≤ k.val from lt)
  rw [Nat.add_mul,one_mul] at le
  have hr := time_bound r
  simp only [joined]
  omega

theorem label_eq :
    (joined s m).label (l,r) = s((j,x),(k,y)) ↔
      l = j ∧ j = k ∧ (plan m).label r = s(x,y) := by
  simp only [Schedule.label,joined,plan,Sym2.eq_iff,Prod.mk.injEq]
  grind

theorem proper_plan (s m : ℕ) : (joined s m).WellFormed := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨j,r⟩ ⟨k,i⟩ eq
    rcases lt_trichotomy j k with lt|e|gt
    · exact ((earlier_block lt r i).ne eq).elim
    · subst k
      simp only [joined,Nat.add_left_cancel_iff] at eq
      exact Prod.ext rfl ((well m).1 eq)
    exact ((earlier_block gt i r).ne eq.symm).elim
  · rintro ⟨j,r⟩ ⟨k,i⟩ eq
    obtain ⟨e,_,h⟩ := (label_eq (l := j) (j := k) (k := k)
      (r := r) (x := (ends i).1) (y := (ends i).2)).mp eq
    exact Prod.ext e ((well m).2.1 h)
  · rintro ⟨j,r⟩ eq
    exact (well m).2.2 r (Prod.mk.inj eq).2

theorem input_slice (j : Fin s) : Slice j (joined s m).input (plan m).input := by
  intro x k y
  constructor
  · intro h
    obtain ⟨⟨l,r⟩,_,eq⟩ := mem_image.mp h
    obtain ⟨_,e,a0⟩ := label_eq.mp eq
    exact ⟨e,mem_image.mpr ⟨r,mem_univ _,a0⟩⟩
  · rintro ⟨eq,h⟩
    obtain ⟨r,_,a0⟩ := mem_image.mp h
    exact mem_image.mpr ⟨(j,r),mem_univ _,label_eq.mpr ⟨rfl,eq,a0⟩⟩

theorem earlier_iff (w : Trial s m d) :
    (j,i) ∈ (joined s m).past (history w) (j,r) ↔ i ∈ (plan m).past (part w j) r := by
  rw [Schedule.past_iff,Schedule.past_iff]
  simp only [joined,Nat.add_lt_add_iff_left]
  rfl

theorem sp_slice (w : Trial s m d) (j : Fin s) (r : Job m) :
    Slice j ((joined s m).sp (history w) (j,r)) ((plan m).sp (part w j) r) := by
  intro x k y
  constructor
  · intro h
    obtain ⟨⟨l,i⟩,hi,eq⟩ := mem_image.mp h
    obtain ⟨rfl,e,a0⟩ := label_eq.mp eq
    exact ⟨e,mem_image.mpr ⟨i,(earlier_iff w).mp hi,a0⟩⟩
  · rintro ⟨e,h⟩
    obtain ⟨i,hi,a0⟩ := mem_image.mp h
    exact mem_image.mpr ⟨(j,i),(earlier_iff w).mpr hi,label_eq.mpr ⟨rfl,e,a0⟩⟩

theorem post_slice (w : Trial s m d) (j : Fin s) (r : Job m) :
    Slice j (insert ((joined s m).label (j,r)) ((joined s m).sp (history w) (j,r)))
      (insert ((plan m).label r) ((plan m).sp (part w j) r)) := by
  intro x k y
  rw [mem_insert,mem_insert,eq_comm,label_eq,sp_slice w j r x k y]
  grind

end
end VFTEmulators.Online.Union
