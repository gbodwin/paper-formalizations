import Spanning.LevelStamp

namespace Spanning.Levels
open Finset
variable {n : ℕ} {I : Input n} (p : Schedule I)

def reps (a : Labels n) (u : Scratch n) (v : Vertex n) (xs : List (Vertex n)) :
    Memory.CPU.Task (List (Vertex n × Vertex n)) :=
  let t := stamp a u xs
  ⟨(requests a v xs).map (fun c => (c,t.val c)),t.steps+23*xs.length+8⟩

theorem reps_cost (a : Labels n) (u : Scratch n) (v : Vertex n) (xs : List (Vertex n)) :
    let q := reps a u v xs
    q.val.length ≤ xs.length ∧ q.steps ≤ 34*xs.length+9 := by
  have e := stamp_steps a u xs
  simp only [reps,List.length_map]
  exact ⟨request_count ..,by omega⟩

theorem reps_iff (a : Labels n) (u : Scratch n) (v c w : Vertex n) (xs : List (Vertex n)) :
    (c,w) ∈ (reps a u v xs).val ↔ a v ≠ some c ∧ firstWith a c xs = some w := by
  constructor
  · intro h
    obtain ⟨d,m,e⟩ := List.mem_map.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    obtain ⟨b,y,yin,hy⟩ := (requested _ _ _ _).mp m
    rw [stamp_eq]
    refine ⟨b,?_⟩
    cases eq : firstWith a d xs with
    | none =>
      have z := List.find?_eq_none.mp eq y yin
      simp [hy] at z
    | some x => rfl
  · rintro ⟨b,h⟩
    have m : w ∈ xs := List.mem_of_find?_eq_some h
    have h0 := List.find?_some h
    have e : a w = some c := of_decide_eq_true h0
    exact List.mem_map.mpr ⟨c,(requested ..).mpr ⟨b,w,m,e⟩,by rw [stamp_eq,h]; rfl⟩

theorem final_reps (u : Scratch n) (v c w : Vertex n) :
    let t := stop p v
    (c,w) ∈ (reps (start p t) u v (p.sample t v)).val ↔ witness p v c = some w := by
  intro t
  rw [reps_iff]
  unfold t
  by_cases h : start p (stop p v) v = some c <;> simp [witness,h,firstWith]

end Spanning.Levels
