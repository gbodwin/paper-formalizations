import PairEight.Output
open Finset
namespace WA.Exec.Four
open Pair (Trail Book best options)
variable {V : Type} [LinearOrder V] [Fintype V] {N : Network V} {F A : Ed V}
    {x y z : V} {Z : Finset V} {a : ℝ} {i k L : ℕ} {r : Trail V}
local notation "n" => Fintype.card V

/-- One best continuation per vertex and remaining budget, stored together.
The cap is measured relative to the same initializer in every layer. -/
def layers (N : Network V) (F : Ed V) (y : V) (L : ℕ) : ℕ → Book V
  | 0 => []
  | k+1 =>
    let T := layers N F y L k
    (vertices V).flatMap fun x =>
      let ts := options N F y x T
      (List.range (L+1)).filterMap fun j =>
        (best (ts.filter fun r => r.count ≤ j)).map fun r => (x,r)

def limited (N : Network V) (F : Ed V) (L : ℕ) (x y : V) : Option (Trail V) :=
  best ((layers N F y L n).filterMap fun p => if p.1 = x then some p.2 else none)

theorem layers_iff : (x,r) ∈ layers N F y L (k+1) ↔ ∃ j ≤ L,
    best ((options N F y x (layers N F y L k)).filter fun t => t.count ≤ j) = some r := by
  rw [layers,List.mem_flatMap]
  constructor
  · rintro ⟨z,_,hz⟩
    obtain ⟨j,hj,e⟩ := List.mem_filterMap.mp hz
    obtain ⟨t,h,eq⟩ := Option.map_eq_some_iff.mp e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨j,Nat.le_of_lt_succ (List.mem_range.mp hj),h⟩
  rintro ⟨j,hj,e⟩
  exact ⟨x,by simp [vertices],List.mem_filterMap.mpr
    ⟨j,List.mem_range.mpr (Nat.lt_succ_of_le hj),by simp [e]⟩⟩

theorem valid (h : (x,r) ∈ layers N F y L k) :
    r.count ≤ L ∧ Path N.real F x y (r.cost:ℝ) r.count r.edges r.nodes := by
  induction k generalizing x r with
  | zero => simp [layers] at h
  | succ k ih =>
    obtain ⟨j,hj,e⟩ := layers_iff.mp h
    obtain ⟨mem,le⟩ := List.mem_filter.mp (Pair.best_mem e)
    refine ⟨(of_decide_eq_true le).trans hj,?_⟩
    rcases Pair.options_iff.mp mem with ⟨rfl,rfl⟩|⟨z,p,hz,f,rfl⟩
    · simp only [Pair.start,Rat.cast_zero]; exact .nil _
    have q := Path.step (G := N.real) f (ih hz).2
    simp only [Pair.step,Rat.cast_add]
    convert q using 1 <;> first | rfl | ext; simp | unfold miss; split <;> simp_all

theorem limited_sound (h : limited N F L x y = some r) :
    r.count ≤ L ∧ Path N.real F x y (r.cost:ℝ) r.count r.edges r.nodes := by
  obtain ⟨⟨z,p⟩,mem,e⟩ := List.mem_filterMap.mp (Pair.best_mem h)
  simp [ite_eq_iff] at e
  obtain ⟨rfl,rfl⟩ := e
  exact valid mem

theorem improve (h : r ∈ options N F y x (layers N F y L k)) (le : r.count ≤ L) :
    ∃ u, (x,u) ∈ layers N F y L (k+1) ∧ (u.cost:ℝ) ≤ r.cost ∧ u.count ≤ r.count := by
  have mem : r ∈ (options N F y x (layers N F y L k)).filter (fun t => t.count ≤ r.count) :=
    List.mem_filter.mpr ⟨h,by simp⟩
  obtain ⟨u,e,lt,_⟩ := Pair.best_le mem
  exact ⟨u,layers_iff.mpr ⟨_,le,e⟩,lt,of_decide_eq_true (List.mem_filter.mp
    (Pair.best_mem e)).2⟩

end WA.Exec.Four
