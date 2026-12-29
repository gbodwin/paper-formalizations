import Spanning.Scalar

namespace Spanning.Memory.CPU
open Sampling Random
variable {n L : ℕ}

/-- The four cells changed in a row. Count and weight are one-dimensional,
forward slots and inverse slots use separate two-dimensional arrays. -/
def patch (a : Index (Vertex n)) (z : Patch (Vertex n)) : Task (Index (Vertex n)) := do
  let _ ← address n z.bin z.slot
  let _ ← address n z.bin z.vertex.val
  let f ← store (a z.bin).slot z.slot z.vertex
  let g ← store (a z.bin).pos z.vertex z.slot
  let counts ← store (fun i => (a i).count) z.bin z.count
  let weights ← store (fun i => (a i).weight) z.bin z.weight
  pure (fun i => ⟨counts i,weights i,
    (Function.update (fun j => (a j).slot) z.bin f) i,
    (Function.update (fun j => (a j).pos) z.bin g) i⟩)

theorem patch_spec (a : Index (Vertex n)) (z : Patch (Vertex n)) :
    (patch a z).val = applyPatch a z ∧ (patch a z).steps = 8 := by
  refine ⟨?_,rfl⟩
  funext i
  by_cases e : i = z.bin
  · subst i
    simp [patch,applyPatch,store]
  · simp [patch,applyPatch,store,e]

def updateRow (push : Bool) (a : Index (Vertex n)) (i D : ℕ) (x : Vertex n) :
    Task (Index (Vertex n)) := do
  let count ← load (fun j => (a j).count) i
  let mass ← load (fun j => (a j).weight) i
  let yes ← test push
  if yes then
    let t ← add count 1
    let u ← add mass D
    patch a ⟨i,t,u,count,x⟩
  else
    let t ← sub count 1
    let u ← sub mass D
    let _ ← address n i x.val
    let _ ← address n i t
    let k ← load (a i).pos x
    let v ← load (a i).slot t
    patch a ⟨i,t,u,k,v⟩

theorem update_spec (ins : Bool) (a : Index (Vertex n)) (i D : ℕ) (x : Vertex n) :
    let p := a i
    let z := if ins then (⟨i,p.count+1,p.weight+D,p.count,x⟩ : Patch (Vertex n))
      else ⟨i,p.count-1,p.weight-D,p.pos x,p.slot (p.count-1)⟩
    (updateRow ins a i D x).val = applyPatch a z ∧ (updateRow ins a i D x).steps ≤ 19 := by
  intro p z
  cases ins
  · exact ⟨(patch_spec a z).1,by exact Nat.le_refl _⟩
  · exact ⟨(patch_spec a z).1,by exact (by decide : 13 ≤ 19)⟩

def changeRow (L : ℕ) (ins : Bool) (a : Index (Vertex n)) (d : Vertex n → ℕ)
    (x : Vertex n) : Task (Index (Vertex n)) := do
  let D ← load d x
  let p ← lt 0 D
  let yes ← test p
  if yes then
    let m ← add D 1
    let k ← doubleLoop m L 0 1
    jump
    let i ← sub (k.getD 0) 1
    updateRow ins a i D x
  else pure a

theorem change_spec (ins : Bool) (a : Index (Vertex n)) (d : Vertex n → ℕ)
    (x : Vertex n) (small : d x < 2^L) :
    (changeRow L ins a d x).val = edit ins a d x ∧
      (changeRow L ins a d x).steps ≤ 7*L+27 := by
  by_cases p : 0 < d x
  · obtain ⟨eq,le⟩ := double_correct (d x+1) L 0 1
    have t : ((findWidth (d x+1) L 0 1).1.getD 0)-1 = Nat.log 2 (d x) := by
      have z := floor_bin p small
      unfold width at z
      cases h : (findWidth (d x+1) L 0 1).1 with
      | none => rw [h] at z; contradiction
      | some k => rw [h] at z; exact Option.some.inj z
    obtain ⟨e,c⟩ := update_spec ins a (Nat.log 2 (d x)) (d x) x
    simp only [changeRow,seq_val,seq_steps,load,lt,test,decide_eq_true_eq,p,ite_true,
      add,jump,sub,eq,t,e]
    refine ⟨?_,by omega⟩
    cases ins <;> simp [edit,p.ne']
  · simp [changeRow,lt,load,test,edit,Nat.eq_zero_of_not_pos p]

end Spanning.Memory.CPU
