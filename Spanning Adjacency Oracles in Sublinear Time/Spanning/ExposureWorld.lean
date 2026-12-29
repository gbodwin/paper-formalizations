import Spanning.MatchingSwap
import Spanning.ExposureMass

namespace Spanning.Lower.Exposure
open Finset
variable {V : Type} {s h : ℕ}

structure World (V : Type) (s : ℕ) where
  color : V → Bool
  M : Matching V s

noncomputable instance [Fintype V] : Fintype (World V s) := by
  classical
  refine Fintype.ofInjective (fun w => (w.color,w.M.mate)) ?_
  rintro ⟨c,⟨m,i,e⟩⟩ ⟨d,⟨n,j,f⟩⟩ eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  rfl

abbrev Pins (V : Type) (s : ℕ) := Finset (PortPair V s × PortPair V s)
variable (H : Pins V s) (p : PortPair V s)

def Locked : Prop := ∃ u ∈ H, u.1 = p ∨ u.2 = p

def Covers (A : Finset V) : Prop := ∀ x, Locked H x → x.1 ∈ A

def reply (w : World V s) := w.M.mate p

variable [Fintype V] (a b : PortPair V s)
def Valid (h : ℕ) (plant : Bool) (w : World V s) : Prop :=
  (if plant then w.color a.1 ≠ w.color b.1 else ∀ v, w.color v = true) ∧
  (∀ x, x ≠ a → x ≠ b → w.color x.1 = w.color (w.M.mate x).1) ∧
  (∀ v, h ≤ (univ.filter fun z => w.color z = w.color v).card)

def Fits (w : World V s) := ∀ u ∈ H, w.M.mate u.1 = u.2

noncomputable def cloud (h : ℕ) (plant : Bool) : Finset (World V s) := by
  classical
  exact univ.filter fun w => Valid a b h plant w ∧ Fits H w

theorem in_cloud {i : Bool} {w : World V s} :
    w ∈ cloud H a b h i ↔ Valid a b h i w ∧ Fits H w := by
  classical
  simp [cloud]

theorem known {i : Bool} (l : Locked H p) :
    ∃ r, ∀ w ∈ cloud H a b h i, reply p w = r := by
  obtain ⟨u,m,e|e⟩ := l
  · subst p
    exact ⟨u.2,fun _ hw => ((in_cloud H a b).mp hw).2 u m⟩
  · subst p
    refine ⟨u.1,fun w hw => ?_⟩
    unfold reply
    rw [← ((in_cloud H a b).mp hw).2 u m,w.M.inv]

variable [DecidableEq V]

theorem reveal (r : PortPair V s) (i : Bool) :
    part (cloud H a b h i) (reply p) r = cloud (insert (p,r) H) a b h i := by
  classical
  ext w
  rw [part,mem_filter,in_cloud,in_cloud]
  simp only [Fits,forall_mem_insert,reply]
  tauto

omit [Fintype V] in
theorem covers_insert {A : Finset V} (e : Covers H A) (r : PortPair V s) :
    Covers (insert (p,r) H) (insert p.1 (insert r.1 A)) := by
  rintro x ⟨u,m,t⟩
  rcases mem_insert.mp m with rfl|m
  · rcases t with rfl|rfl <;> simp
  exact mem_insert_of_mem (mem_insert_of_mem (e x ⟨u,m,t⟩))

end Spanning.Lower.Exposure
