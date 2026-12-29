import Restoration.Search
import Restoration.Algorithm

namespace Restoration
open Search
noncomputable section

variable {V E : Type} [DecidableEq E] {G : Graph V E} {p : Path G}
variable {F : Finset E} {k skip : ℕ}
variable (solver : Matcher E) (H : Distances G F) (K : Distances G ∅)

/-- Each output record has two vertex indices and the actual retained failures. -/
def records (p : Path G) (k skip : ℕ) :=
  (run (Path.accepts solver H K p (F.card/k)) p.n skip 0 (p.n+1)).map fun z =>
    (z.1,z.2,(Path.result solver H K p z.1 z.2).1)

/-- Interpret the returned records in order. With skip = 1 the edge
immediately after each nonfinal interval is exceptional. -/
def Output (p : Path G) (F : Finset E) (k skip : ℕ)
    (out : List (ℕ × ℕ × Finset E)) : Prop :=
  ∃ (m : ℕ) (cut : ℕ → ℕ) (D : ℕ → Finset E),
    let stop i := if i < m then cut (i+1)-skip else p.n
    m ≤ 8*k ∧ m ≤ p.n ∧ cut 0 = 0 ∧ cut (m+1) = p.n ∧
    (∀ i < m, cut i < cut (i+1) ∧ stop i + skip = cut (i+1)) ∧
    (∀ i ≤ m, cut i ≤ stop i ∧ stop i ≤ p.n ∧ D i ⊆ F ∧
      (D i).card ≤ F.card/k ∧ p.Valid (D i) (cut i) (stop i)) ∧
    out = (List.range (m+1)).map (fun i => (cut i,stop i,D i)) ∧
    out.length * (p.n.log2+2) ≤ (p.n+1)*(p.n+2)

theorem theorem26 (v : p.Valid F 0 p.n) (hk : 0 < k) (hs : skip ≤ 1)
    (unit : skip = 0 → UnitWeights G) :
    Output p F k skip (records solver H K p k skip) := by
  let r := F.card/k
  let P := Path.accepts solver H K p r
  have base : ∀ i ≤ p.n, P i i := fun i _ => Path.empty_pass solver H K p r i
  have one : skip = 0 → ∀ i < p.n, P i (i+1) :=
    fun hz _ hi => Path.unit_pass solver H K v (unit hz) r hi
  obtain ⟨g, runEq, len⟩ := run_spec hs base one (Nat.zero_le p.n) (p.n+1) (by omega)
  let stop i := if i < g.m then g.cut (i+1)-skip else p.n
  let D i := (Path.result solver H K p (g.cut i) (stop i)).1
  have bound : ∀ i ≤ g.m, g.cut i ≤ p.n := fun i hi =>
    (g.mono (by omega : i ≤ g.m+1)).trans_eq g.finish
  have pick : ∀ i ≤ g.m, endpoint P p.n (g.cut i) = stop i := by
    intro i hi
    unfold stop
    split
    · next lt => exact g.pass i lt
    · next ge =>
      have eq : i = g.m := by omega
      rw [eq]
      exact g.final
  have spec : ∀ i ≤ g.m, g.cut i ≤ stop i ∧ stop i ≤ p.n ∧
      P (g.cut i) (stop i) ∧ (stop i < p.n → ¬ P (g.cut i) (stop i+1)) := by
    intro i hi
    rw [← pick i hi]
    exact endpoint_spec (bound i hi) (base _ (bound i hi))
  let B := Greedy.intervals p g hs unit
  have excess : ∀ s i, i < B.m → B.Light s i → r < (B.charges s F i).card := by
    intro s i hi li
    have hm : i < g.m := hi
    have endEq : stop i = g.cut (i+1)-skip := by simp [stop, hm]
    have fail := (spec i hm.le).2.2.2
    rw [endEq] at fail
    exact B.faultReduce_count s solver H K v hi li (lt_of_not_ge (fail (g.room i hm)))
  have cnt : g.m ≤ 8*k :=
    strict_count hk (B.adjacencies v (Greedy.skip_lb unit) r excess)
  have out : records solver H K p k skip =
      (List.range (g.m+1)).map (fun i => (g.cut i,stop i,D i)) := by
    unfold records
    rw [runEq]
    simp only [pieces, List.map_map, Function.comp_def]
    rfl
  refine ⟨g.m, g.cut, D, cnt, by omega, g.first, g.finish, ?_, ?_, out, ?_⟩
  · intro i hi
    have h := g.strict i hi
    simp only [hi, ↓reduceIte]
    exact ⟨h, Nat.sub_add_cancel (by omega)⟩
  · intro i hi
    obtain ⟨lo, top, ok, _⟩ := spec i hi
    have cert := Path.valid_result solver H K (v.sub (Nat.zero_le _) lo top le_rfl)
    exact ⟨lo, top, cert.1, ok, cert.2.1.1⟩
  · rw [out, List.length_map, List.length_range]
    exact rounds _ _ (by omega)

theorem theorem7 (unit : UnitWeights G) (v : p.Valid F 0 p.n)
    (hk : 0 < k) (_ : k ≤ F.card) :
    Output p F k 0 (records solver H K p k 0) :=
  theorem26 solver H K v hk (Nat.zero_le _) (fun _ => unit)

theorem theorem8 (v : p.Valid F 0 p.n) (hk : 0 < k) (_ : k ≤ F.card) :
    Output p F k 1 (records solver H K p k 1) :=
  theorem26 solver H K v hk le_rfl (fun h => (Nat.one_ne_zero h).elim)

end
end Restoration
