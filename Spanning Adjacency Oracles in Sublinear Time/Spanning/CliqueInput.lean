import Spanning.Planted

namespace Spanning.Lower
open Finset
variable {n : ℕ}

def cliqueGraph (S : Finset (Vertex n)) : Graph (Vertex n) :=
  univ.filter fun e => e.1 < e.2 ∧ side S e.1 = side S e.2

theorem clique_key (S : Finset (Vertex n)) (x y : Vertex n) :
    key x y ∈ cliqueGraph S ↔ x ≠ y ∧ side S x = side S y := by
  rcases lt_trichotomy x y with h|h|h
  · simp [cliqueGraph,key,min_eq_left h.le,max_eq_right h.le,h,h.ne]
  · subst y
    simp [cliqueGraph,key]
  · rw [key_swap]
    simp [cliqueGraph,key,min_eq_left h.le,max_eq_right h.le,h,h.ne',eq_comm]

noncomputable def raw (G : Graph (Vertex n)) (x : Vertex n) :=
  (univ.filter fun y => key x y ∈ G).toList

theorem raw_mem (G : Graph (Vertex n)) (x y : Vertex n) :
    y ∈ raw G x ↔ key x y ∈ G := by simp [raw]

noncomputable def cliques (S : Finset (Vertex n)) : Input n where
  graph := cliqueGraph S
  simple := fun _ h => (mem_filter.mp h).2.1
  neighbors := raw (cliqueGraph S)
  unique := fun _ => nodup_toList _
  exactList := raw_mem _

theorem add_key (S : Finset (Vertex n)) (x y u v : Vertex n)
    (a : u ≠ x) (b : u ≠ y) :
    key u v ∈ joined S (x,y) ↔ key u v ∈ cliqueGraph S := by
  have ne : key u v ≠ key x y := by
    rcases le_total u v with h|h <;> rcases le_total x y with k|k <;>
      simp [key,min_eq_left h,max_eq_right h,min_eq_right h,max_eq_left h,
        min_eq_left k,max_eq_right k,min_eq_right k,max_eq_left k,a,b]
  simp [joined,cliqueGraph,ne]

/-- Preserve arbitrary lists verbatim except at the two endpoints. -/
noncomputable def plant (I : Input n) (S : Finset (Vertex n)) (g : I.graph = cliqueGraph S)
    (x y : Vertex n) : Input n where
  graph := joined S (x,y)
  simple := joined_simple S (x,y)
  neighbors u := if u = x ∨ u = y then raw (joined S (x,y)) u else I.neighbors u
  unique u := by split <;> [exact nodup_toList _; exact I.unique u]
  exactList u v := by
    split
    · exact raw_mem ..
    · rename_i h
      rw [I.exactList,g,add_key S x y u v (fun e => h (.inl e)) (fun e => h (.inr e))]

variable {I : Input n} {S : Finset (Vertex n)} {x y : Vertex n}

theorem plant_agrees (g : I.graph = cliqueGraph S) (p : Probe n)
    (a : x ∉ p.touches I) (b : y ∉ p.touches I) :
    (plant I S g x y).reply p = I.reply p := by
  have fixed (u : Vertex n) (m : u ∈ p.touches I) :
      (plant I S g x y).neighbors u = I.neighbors u := by
    have h : ¬(u = x ∨ u = y) := by rintro (rfl|rfl); exact a m; exact b m
    simp only [plant,h,↓reduceIte]
  cases p with
  | degree u =>
    simp only [Input.reply,Input.degree,fixed u (by simp [Probe.touches])]
  | matrix u v =>
    have m : u ≠ x := by rintro rfl; exact a (by simp [Probe.touches])
    have k : u ≠ y := by rintro rfl; exact b (by simp [Probe.touches])
    simp only [Input.reply,Input.adj,plant,g,add_key S x y u v m k]
  | entry u j =>
    have m : u ∈ (Probe.entry u j).touches I := by
      cases h : I.entry u j <;> simp [Probe.touches,h]
    simp only [Input.reply,Input.entry,fixed u m]

end Spanning.Lower
