import Ties.Round
namespace VeryFaulty.Source.Tie
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {R : Rel V} {t : V}
  {S T : Finset V} {f L : ℕ} (π : Rule V)

def interior (P : Rel V) (t : V) (T E : Finset V) : Rel V :=
  fun x y => prune P t T E x y ∧ x ∉ T

omit [Fintype V] [DecidableEq V] in
theorem outside {P : Rel V} {E : Finset V} {x y : V} {a : ℕ}
    (h : x ∉ T) (p : Path (prune P t T E) x y a) : Path (interior P t T E) x y a := by
  induction p with
  | nil => exact .nil _
  | step e _ ih => exact .step ⟨e,h⟩ (ih e.2.2.1)

omit [DecidableEq V] in
theorem long {P : Rel V} {E : Finset V} {s x : V} {a b c : ℕ}
    (p : Best P s t (a+1)) (q : Path P s x b) (r : Path (prune P t T E) x t (c+1))
    (eq : b+c = a) : c ≤ (candidates P (interior P t T E) s t).card := by
  cases c with
  | zero => exact Nat.zero_le _
  | succ c =>
    cases r with
    | step e w =>
      exact many (fun _ _ m => m.1.1) p (q.append e.1) (outside e.2.2.1 w) (by omega)

/-- Only internal vertices of the prescribed detour qualify.
There must be a positive suffix and its source cannot be in T. -/
noncomputable def suffixes (R : Rel V) (sym : Bool) (t : V) (T : Finset V) (z : Scenario V f) :=
  let P := π.pick (alive R sym (readFaults z)) t
  candidates P (interior P t T (Near (π.pick R t) t 1 T)) z.1 t

theorem with_sample (pl : Plan (π.pick R t) S t T) (sym : Bool) (W : Finset V)
    (hitW : ∀ z : Scenario V (f+1), L ≤ (suffixes π R sym t T z).card →
      ∃ x ∈ W, x ∈ suffixes π R sym t T z) :
    ∀ J, Endings π (prune R t T (Near (π.pick R t) t 1 T)) sym
      (Near (π.pick R t) t L T ∪ W) t J f →
      Endings π R sym S t (Near (π.pick R t) t 1 T ∪ J) (f+1) := by
  classical
  let E := Near (π.pick R t) t 1 T
  let P := fun F => π.pick (alive R sym F) t
  let A := fun (s : V) (F : Edges V) => candidates (P F) (interior (P F) t T E) s t
  let U := Near (π.pick R t) t L T ∪ W
  intro J cov s hs F hc a p
  by_cases hn : Last (P F) s t E a
  · obtain ⟨x,hx,q,e⟩ := hn
    exact ⟨x,mem_union_left _ hx,q,e⟩
  have n : (rest sym F t T E).card ≤ f := by have := charge π pl hs p hn; unfold E; omega
  have st : s ∈ T := by
    obtain ⟨B,hb,sp⟩ := pl.2.2 _ hs
    obtain ⟨d,_,best⟩ := shortest (p.1.mono (Q := R) (fun _ _ h => h.1))
    have ne := (best_tail p).1
    cases d with
    | zero => cases best.1; exact (ne rfl).elim
    | succ d => exact hb (sp.2.1 d (π.realize best) ne)
  obtain ⟨x,hx,b,c,q,r,eq⟩ := Tie.split π st pl.1 p hn
  have use : ∃ y ∈ U, Suffix (P F) (prune (P F) t T E) s t y a := by
    by_cases h : x ∈ Near (π.pick R t) t L T
    · exact ⟨x,mem_union_left _ h,b,c,q,r,eq⟩
    have len : L ≤ c := by
      obtain ⟨m,le,w⟩ := lift_path π (r.mono (Q := R) (fun _ _ e => (π.sub e.1).1))
      by_contra! short
      exact h (mem_filter.mpr ⟨hx,m,by omega,w⟩)
    have large : L ≤ (A s F).card := len.trans (long (chosen π p) q r eq)
    obtain ⟨z,hz,hf⟩ := encode s F hc
    have hA : L ≤ (A z.1 (readFaults z)).card := by rw [hz,hf]; exact large
    obtain ⟨y,hy,hc'⟩ := hitW z hA
    change y ∈ A z.1 (readFaults z) at hc'
    rw [hz,hf] at hc'
    obtain ⟨d,hd,hu⟩ := (mem_filter.mp hc').2
    have he : d = a := by
      have pp := chosen π p
      have := pp.2 hd.1; have := hd.2 pp.1; omega
    obtain rfl := he
    obtain ⟨d,m,q',r',e⟩ := hu
    exact ⟨y,mem_union_right _ hy,d,m,q',r'.mono (fun _ _ h => h.1),e⟩
  obtain ⟨y,hy,hr⟩ := use
  obtain ⟨v,hv,m,e⟩ := recurse π cov p hy hr n
  exact ⟨v,mem_union_right _ hv,m,e⟩

end VeryFaulty.Source.Tie
