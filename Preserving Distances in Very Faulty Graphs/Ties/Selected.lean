import Ties.Full

namespace VeryFaulty.Source.Tie
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {R : Rel V} {S E : Finset V}
  {sym : Bool} {t : V} {k f L : ℕ} (π : Rule V)

omit [Fintype V] [DecidableEq V] in
theorem last_mem (h : Endings π R sym S t E f) {s x : V} {F : Edges V} {a : ℕ}
    (hs : s ∈ S) (hf : F.card ≤ f) (p : Best (alive R sym F) s t (a+1))
    (q : Path (π.pick (alive R sym F) t) s x a) : x ∈ E := by
  obtain ⟨v,hv,u,_⟩ := h hs F hf p
  obtain ⟨rfl,_⟩ := synchronize (π.single _ t) (fun _ _ e => e) (fun _ _ e => e) q u
  exact hv

/-- Each residual instance contributes its prescribed last edges to
the same final E. Empty and zero-length paths have no such edge. -/
def Recorded (sym : Bool) (t : V) (L k : ℕ) (E : Finset V) :
    (f : ℕ) → Rel V → Finset V → (tape V L k f).Ω → Prop
  | 0,R,S,_ => Endings π R sym S t E 0
  | f+1,R,S,z =>
    let T := BFS.support (π.pick R t) S t
    let B := Near (π.pick R t) t 1 T
    let U := Near (π.pick R t) t (threshold L f) T ∪ capped z.1
    Endings π R sym S t E (f+1) ∧ Recorded sym t L k E f (prune R t T B) U z.2

theorem record {z : (tape V L k f).Ω} (h : AllRounds π sym t L k f R S z)
    (sub : runTarget π sym t L k f R S z ⊆ E) : Recorded π sym t L k E f R S z := by
  induction f generalizing R S with
  | zero =>
    rw [Recorded]
    intro s hs F hf a p
    obtain ⟨x,hx,q,e⟩ := head π h hs F hf p
    exact ⟨x,sub hx,q,e⟩
  | succ f ih =>
    refine ⟨?_,ih h.2 ?_⟩
    · intro s hs F hf a p
      obtain ⟨x,hx,q,e⟩ := head π h hs F hf p
      exact ⟨x,sub hx,q,e⟩
    · exact fun _ hx => sub (mem_union_right _ hx)

theorem lemma24 {z : (tape V L k f).Ω} (h : AllRounds π sym t L k f R S z) :
    Recorded π sym t L k (runTarget π sym t L k f R S z) f R S z :=
  record π h (Subset.refl _)

omit [Fintype V] [DecidableEq V] in
/-- If the output is queried with the very same rule, its chosen
surviving route and the chosen input route coincide edge for edge. -/
theorem same_output {H : Edges V} (sw : Sourcewise R sym S f H)
    (kept : Retains π R sym S f H) {F : Edges V} {s : V} {a : ℕ}
    (hs : s ∈ S) (hf : F.card ≤ f) (p : Best (alive R sym F) s t a) :
    Path (both (π.pick (alive R sym F) t) (π.pick (alive (arcs sym H) sym F) t)) s t a :=
  π.persist p (kept hs F hf p) (fun _ _ _ _ e => ⟨sw.1 e.1,e.2⟩)

end VeryFaulty.Source.Tie
