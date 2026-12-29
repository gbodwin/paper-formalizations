import Directed.EmitIssue
namespace Directed.Emit
open Maker Height Finset Adaptive Online
variable {V : Type} [Fintype V] [LinearOrder V] (G : V → V → Prop) [DecidableRel G]
    (cmp : ℚ → ℚ → Bool) (L : ℚ) (P : Finset (Pair V)) (U : Finset V) (w : Family V) (B : ℚ)

abbrev Bundle (V : Type) [Fintype V] (L : ℚ) :=
  List (Pair V × Option (Message V L))

def batch : (Family V × ℚ) × Bundle V L :=
  let jobs := table ((ordered P).map Subtype.val) fun j => Emit.run G U j.1 j.2 B L (w j)
  let z := cache P (fun j => match jobs.lookup j with | none => Maker.next G U B w j | some t => t.1)
  (if cmp (weight P U w) (weight P U z) then (z,4*B) else (w,B),
    jobs.map fun p => (p.1,p.2.2))

theorem batch_eq : (batch G cmp L P U w B).1 = update G cmp P U w B := by
  have eq : (fun j => match (table ((ordered P).map Subtype.val) fun i =>
      Emit.run G U i.1 i.2 B L (w i)).lookup j with | none => Maker.next G U B w j | some t => t.1)
      = Maker.next G U B w := by
    funext j
    rw [lookup_table]
    split_ifs
    · exact run_eq G U j.1 j.2 B L (w j)
    rfl
  simp only [batch,eq,cache_eq,update]

theorem log_eq : (batch G cmp L P U w B).2 =
    table ((ordered P).map Subtype.val) (fun j => (Emit.run G U j.1 j.2 B L (w j)).2) := by
  simp only [batch,table,List.map_map,Function.comp_def]

theorem log_length : (batch G cmp L P U w B).2.length = P.card := by
  rw [log_eq]
  simp only [table,List.length_map,(sorted P).2.2]

theorem batch_lookup (j : ↥P) : (batch G cmp L P U w B).2.lookup j.val =
    some (Emit.run G U j.val.1 j.val.2 B L (w j.val)).2 := by
  rw [log_eq,lookup_table]
  apply ite_eq_left
  refine List.mem_map.mpr ⟨j,?_,rfl⟩
  rw [← List.mem_toFinset,(sorted P).2.1]
  exact mem_attach _ _

def Valid (j : Pair V) (m : Option (Message V L)) : Prop :=
  match m with
  | none => needs G U j.1 j.2 B = false
  | some v => needs G U j.1 j.2 B = true ∧ verify G U j.1 j.2 B L v = true ∧
      proposal U L v = quick G U B (w j) j.1 j.2

theorem batch_valid {r : ℕ} (v : OK G P U (real w) B) (hb : (0:ℝ) ≤ B)
    (h : Ready L (r+1) B w) (j : ↥P) :
    ∃ m, (batch G cmp L P U w B).2.lookup j.val = some m ∧ Valid G L U w B j m := by
  rw [batch_lookup]
  refine ⟨_,rfl,?_⟩
  have eq := run_eq G U j.val.1 j.val.2 B L (w j)
  by_cases need : needs G U j.val.1 j.val.2 B = true
  · obtain ⟨t,e,c,_⟩ := issue_total G U j.val.1 j.val.2 B L (w j)
      (v.nn j) (v.cap j) (v.far j) hb h.bound
    simp only [Emit.run,need,↓reduceIte,e,Valid] at eq ⊢
    exact ⟨trivial,c,eq⟩
  simp [Emit.run,need,Valid]
end Directed.Emit
