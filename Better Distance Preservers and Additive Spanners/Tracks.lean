import LocalDelete
namespace Better.Greedy
open Finset
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Unreachable pairs contribute zero steps. No choice is constrained
by the choices for other demands. -/
structure Track (G : SimpleGraph V) (p : V × V) where
  n : ℕ
  atV : ℕ → V
  step : ∀ i, i < n → (atV i,atV (i+1)) ∈ arcs G
  ends : 0 < n ∨ G.Reachable p.1 p.2 → atV 0 = p.1 ∧ atV n = p.2
  sh : Short (arcs G) p.1 p.2 n

abbrev Table (G : SimpleGraph V) := (p : V × V) → Track G p

def track {p : V × V} (r : Route (arcs G) (arcs G) p) : Track G p :=
  ⟨r.n,r.w.atV,r.w.step,fun _ => ⟨r.w.first,r.w.last⟩,r.sh⟩

def fixed (π : Scheme G) : Table G := fun p => track (π p)

theorem exists_table (G : SimpleGraph V) : Nonempty (Table G) := by
  have a (p : V × V) : Nonempty (Track G p) := by
    by_cases h : G.Reachable p.1 p.2
    · obtain ⟨r⟩ := (paths_iff (G := G) le_rfl {p}).mp
        (fun _ _ => rfl) p (by simp) h
      exact ⟨track r⟩
    exact ⟨⟨0,fun _ => p.1,by simp,by simp [h],fun _ _ => Nat.zero_le _⟩⟩
  exact ⟨fun p => Classical.choice (a p)⟩

def Track.route {p : V × V} (t : Track G p) (h : 0 < t.n ∨ G.Reachable p.1 p.2) :
    Route (arcs G) (arcs G) p :=
  ⟨t.n,⟨t.atV,(t.ends h).1,(t.ends h).2,t.step⟩,t.sh⟩

def rest (π : Table G) (P : Arcs V) : SimpleGraph V where
  Adj x y := ∃ p ∈ P, ∃ i < (π p).n, s(x,y) = s((π p).atV i,(π p).atV (i+1))
  symm := ⟨fun x y h => by rwa [Sym2.eq_swap]⟩
  loopless := ⟨fun x h => by
    obtain ⟨p,_,i,hi,e⟩ := h
    have m := G.mem_edgeSet.mpr (mem_arcs.mp ((π p).step i hi))
    rw [← e] at m
    exact (G.mem_edgeSet.mp m).ne rfl⟩

theorem rest_eq (π : Table G) (P : Arcs V) :
    (rest π P).edgeSet =
      {e | ∃ p ∈ P, ∃ i < (π p).n, e = s((π p).atV i,(π p).atV (i+1))} := by
  ext e
  induction e using Sym2.inductionOn with
  | _ x y => rfl

theorem fixed_eq (π : Scheme G) (P : Arcs V) :
    (rest (fixed π) P).edgeSet = overlay π P := rest_eq _ _

def Exact (G H : SimpleGraph V) (P : Arcs V) :=
  H ≤ G ∧ ∀ p ∈ P, H.edist p.1 p.2 = G.edist p.1 p.2

theorem rest_exact (π : Table G) (P : Arcs V) : Exact G (rest π P) P := by
  have le : rest π P ≤ G := by
    rintro x y ⟨p,_,i,hi,e⟩
    rw [← SimpleGraph.mem_edgeSet,e]
    exact mem_arcs.mp ((π p).step i hi)
  refine ⟨le,(paths_iff le P).mpr ?_⟩
  intro p hp reach
  have a := (π p).ends (Or.inr reach)
  exact ⟨⟨(π p).n,⟨(π p).atV,a.1,a.2,fun i hi =>
    mem_arcs.mpr (show (rest π P).Adj _ _ from ⟨p,hp,i,hi,rfl⟩)⟩,(π p).sh⟩⟩
end Better.Greedy
