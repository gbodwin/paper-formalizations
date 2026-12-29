import CandidateScale
import PathDiscrepancy.FiniteDrawings

/-! The exact subdivision graph has rungs only at multiples of k.
It and its companion inherit the two original planar drawings. -/
namespace PathDiscrepancy.Ladder.Candidate
open Finset Extrema
variable {n k : ℕ} {F : Finset (Finset ℕ)}

def keep (k : ℕ) : Sym2 V → Prop := Sym2.lift ⟨fun u v => u.1 ≠ v.1 ∨ k ∣ u.1, by
  intro u v
  by_cases h : u.1 = v.1
  · simp [h]
  simp [h,Ne.symm h]⟩

def thin (k : ℕ) (u v : V) := grid u v ∧ keep k s(u,v)

noncomputable def thinKeys (n k : ℕ) : Finset (Sym2 V) := by
  classical
  exact (keys (n*k+1)).filter (keep k)

theorem key_iff {e : Sym2 V} :
    e ∈ thinKeys n k ↔ e ∈ keys (n*k+1) ∧ keep k e := by
  classical
  exact mem_filter

theorem drawings (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] (n k : ℕ) :
    planeGraphs R (fun u v : verts (n*k+1) => thin k u v) ∧
    planeGraphs R (fun a b : thinKeys n k => line a b) := by
  obtain ⟨⟨e,x,y,f,eq,d⟩,_⟩ := finite_drawings R (n*k+1)
  constructor
  · refine ⟨fun u v => e u v ∧ keep k s(u.val,v.val),x,y,f,?_,d.distinct,
      fun u v h => d.ends u v h.1,fun u v h => d.clear u v h.1,
      fun u v p q h g => d.disjoint u v p q h.1 g.1⟩
    intro u v
    change grid u.val v.val ∧ keep k s(u.val,v.val) ↔
      (e u v ∧ keep k s(u.val,v.val)) ∨ (e v u ∧ keep k s(v.val,u.val))
    rw [show grid u.val v.val ↔ e u v ∨ e v u from eq u v,
      or_and_right,Sym2.eq_swap (a := v.val) (b := u.val)]
  let i : thinKeys n k → Slot := fun a => (mem_image.mp (key_iff.mp a.property).1).choose
  have tag : ∀ a : thinKeys n k, keyAt (i a) = a.val := fun a =>
    (mem_image.mp (key_iff.mp a.property).1).choose_spec.2
  have inj : Function.Injective i := by
    intro a b h
    exact Subtype.ext ((tag a).symm.trans ((congrArg keyAt h).trans (tag b)))
  refine ⟨_,_,_,_,?_,(line_layout.pull inj).plane R⟩
  intro a b
  exact (show line a.val b.val ↔ link (i a) (i b) ∨ link (i b) (i a) by
    rw [← tag a,← tag b,link_iff])

theorem thin_walk (X : Finset ℕ) (s : Bool) (m : ℕ) :
    (path (scatter k X) s m).IsChain (thin k) := by
  induction m generalizing s with
  | zero => exact .nil
  | succ m ih =>
    have rail : ∀ b, ((m,b)::path (scatter k X) b m).IsChain (thin k) := by
      intro b
      have g := ih b
      cases m with
      | zero => exact .singleton _
      | succ j =>
        obtain ⟨p,e⟩ := head (scatter k X) b j
        rw [e] at g ⊢
        exact List.isChain_cons_cons.mpr ⟨⟨.inr ⟨rfl,.inl rfl⟩,by simp [keep]⟩,g⟩
    rw [path]
    split
    · rename_i h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact List.isChain_cons_cons.mpr
        ⟨⟨.inl ⟨rfl,by cases s <;> simp⟩,by simp [keep]⟩,rail _⟩
    exact rail _

theorem thin_support {p : List V} (hp : p ∈ family (n*k+1) (rows k F))
    (chain : p.IsChain (thin k)) : Edges.row p ⊆ thinKeys n k := by
  intro e he
  apply key_iff.mpr
  refine ⟨(support hp).2 he,?_⟩
  obtain ⟨⟨x,y⟩,m,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
  have pair : [x,y] <:+: p := (pair_mem _ _).mp m
  exact (List.isChain_cons_cons.mp (List.IsChain.infix chain pair)).1.2

theorem unpack (ok : fits n F) {p : List V} (hp : p ∈ family (n*k+1) (rows k F)) :
    ∃ X ⊆ range n, ∃ s, p = path (scatter k X) s (n*k+1) := by
  obtain ⟨⟨Y,s⟩,m,rfl⟩ := mem_image.mp hp
  have hy : Y ∈ insert ∅ (rows k F) := (mem_product.mp m).1
  rcases mem_insert.mp hy with rfl|h
  · exact ⟨∅,empty_subset _,s,by simp [scatter]⟩
  obtain ⟨X,hx,rfl⟩ := mem_image.mp h
  exact ⟨X,ok _ hx,s,rfl⟩

end PathDiscrepancy.Ladder.Candidate
