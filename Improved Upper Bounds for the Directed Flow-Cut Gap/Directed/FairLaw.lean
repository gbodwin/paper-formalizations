import Directed.FairBuild
import Directed.FairLimit
noncomputable section
namespace Directed.Fair
open Adaptive Finset
variable {X Y : Type}

def RatVal (x : ℝ) := ∃ q : ℚ, (q:ℝ) = x
theorem rat_zero : RatVal 0 := ⟨0, by simp⟩
theorem rat_one : RatVal 1 := ⟨1, by simp⟩
theorem RatVal.sub {x y} (h : RatVal x) (g : RatVal y) : RatVal (x-y) := by
  obtain ⟨a,rfl⟩ := h; obtain ⟨b,rfl⟩ := g; exact ⟨a-b,by simp⟩
theorem RatVal.div {x y} (h : RatVal x) (g : RatVal y) : RatVal (x/y) := by
  obtain ⟨a,rfl⟩ := h; obtain ⟨b,rfl⟩ := g; exact ⟨a/b,by simp⟩
theorem RatVal.mul {x y} (h : RatVal x) (g : RatVal y) : RatVal (x*y) := by
  obtain ⟨a,rfl⟩ := h; obtain ⟨b,rfl⟩ := g; exact ⟨a*b,by simp⟩
theorem RatVal.add {x y} (h : RatVal x) (g : RatVal y) : RatVal (x+y) := by
  obtain ⟨a,rfl⟩ := h; obtain ⟨b,rfl⟩ := g; exact ⟨a+b,by simp⟩

theorem rat_sum (s : Finset X) {w : X → ℝ} (h : ∀ i ∈ s, RatVal (w i)) :
    RatVal (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using rat_zero
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h _ (mem_insert_self ..)).add (ih fun j hj => h _ (mem_insert_of_mem hj))

theorem mix (w : X → ℝ) (nn : ∀ x, 0 ≤ w x) (hq : ∀ x, RatVal (w x))
    (s : Finset X) (hp : 0 < ∑ x ∈ s, w x) :
    ∃ c : Code X, c.ok ∧ c.depth ≤ s.card ∧
      ∀ f, (∑ x ∈ s, w x)*c.val f = ∑ x ∈ s, w x*f x := by
  classical
  have live : s.Nonempty := nonempty_iff_ne_empty.mpr (fun e => by simp [e] at hp)
  obtain ⟨x,_⟩ := live
  unfold RatVal at hq
  choose a ha using hq
  let t := build a x s.toList
  have hnn : ∀ j, 0 ≤ a j := fun j => (Rat.cast_nonneg (K:=ℝ)).mp (by rw [ha]; exact nn j)
  obtain ⟨_,hc,hd,he⟩ := build_spec a x hnn s.toList
  refine ⟨t.2,hc,hd.trans (length_toList _).le,?_⟩
  have eq : (t.1:ℝ) = ∑ j ∈ s, w j := by
    unfold t
    clear he hc hd
    have eq := List.sum_toFinset w (nodup_toList s)
    rw [toList_toFinset] at eq
    rw [eq]
    generalize s.toList = l
    induction l with
    | nil => simp [build]
    | cons _ _ ih => simp only [build,Rat.cast_add,ha,List.map_cons,List.sum_cons,ih]
  intro f
  rw [← eq]
  refine (he f).trans ?_
  rw [← List.sum_toFinset _ (nodup_toList s),toList_toFinset]
  simp only [ha]

def Implements (p : Law X) (d : ℕ) :=
  ∃ c : Code p.I, c.ok ∧ c.depth ≤ d ∧ ∀ f, c.val f = ∑ i, p.wt i*f i

theorem compile (p : Law X) (hq : ∀ i, RatVal (p.wt i)) {d : ℕ} (hd : Fintype.card p.I ≤ d) :
    Implements p d := by
  obtain ⟨c,hc,hl,h⟩ := mix p.wt p.nn hq univ (by rw [p.total]; norm_num)
  exact ⟨c,hc,hl.trans (by simpa using hd),fun f => by simpa [p.total] using h f⟩
end Directed.Fair
