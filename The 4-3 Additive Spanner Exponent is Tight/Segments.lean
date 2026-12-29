import Additive
/-! Subdivide a unique geodesic at integer offsets, then discard the
unselected edges. Uniqueness is tested against all vertex sequences. -/
namespace Segments
open SimpleGraph AdditiveLB
variable {V I : Type} {G H : SimpleGraph V} {w : ℕ → V} {n : ℕ}

def Steps (G : SimpleGraph V) (w : ℕ → V) (n : ℕ) : Prop :=
  ∀ i < n, G.Adj (w i) (w (i+1))

structure Unique (G : SimpleGraph V) (w : ℕ → V) (n : ℕ) : Prop where
  steps : Steps G w n
  shortest : ∀ (q : ℕ → V) (m : ℕ), Steps G q m → q 0 = w 0 → q m = w n → m ≤ n →
    m = n ∧ ∀ i ≤ n, q i = w i

theorem Unique.distance (h : Unique G w n) : G.edist (w 0) (w n) = ↑n := by
  have upper (i : ℕ) (hi : i ≤ n) : G.edist (w 0) (w i) ≤ ↑i := by
    induction i with
    | zero => simp
    | succ i ih =>
      apply concat (ih (by omega))
      rw [edist_eq_one_iff_adj.mpr (h.steps i hi),Nat.cast_one]
  refine le_antisymm (upper n le_rfl) ?_
  apply le_iInf
  intro p
  apply ENat.natCast_le_natCast.mpr
  by_contra! lt
  exact lt.ne (h.shortest p.getVert p.length (fun _ h' ↦ p.adj_getVert_succ h')
    p.getVert_zero p.getVert_length lt.le).1

theorem Unique.segment (h : Unique G w n) (a d : ℕ) (fits : a+d ≤ n) :
    Unique G (fun i ↦ w (a+i)) d := by
  refine ⟨fun i hi ↦ h.steps (a+i) (by omega),?_⟩
  intro q m adj start last short
  change q 0 = w a at start
  change q m = w (a+d) at last
  let v (i : ℕ) := if i < a then w i else if i ≤ a+m then q (i-a) else w (i-m+d)
  have front (i : ℕ) (hi : i ≤ a) : v i = w i := by
    rcases hi.eq_or_lt with rfl|lt
    · simp [v,start]
    · simp [v,lt]
  have middle (i : ℕ) (lo : a ≤ i) (hi : i ≤ a+m) : v i = q (i-a) := by
    simp [v,not_lt.mpr lo,hi]
  have back (i : ℕ) (hi : a+m ≤ i) : v i = w (i-m+d) := by
    rcases hi.eq_or_lt with eq|lt
    · subst i
      rw [middle _ (by omega) le_rfl,Nat.add_sub_cancel_left,last,Nat.add_sub_cancel]
    · simp [v,not_le.mpr lt,show ¬ i < a by omega]
  have step : Steps G v (n-d+m) := by
    intro i hi
    by_cases x : i < a
    · rw [front _ x.le,front _ x]
      exact h.steps i (by omega)
    by_cases y : i < a+m
    · rw [middle _ (by omega) y.le,middle _ (by omega) y,show i+1-a = i-a+1 by omega]
      exact adj _ (by omega)
    rw [back _ (by omega),back _ (by omega),show i+1-m+d = i-m+d+1 by omega]
    exact h.steps _ (by omega)
  obtain ⟨e,eq⟩ := h.shortest v _ step (front _ (by omega))
    ((back _ (by omega)).trans (congrArg w (by omega))) (by omega)
  refine ⟨by omega,fun i hi ↦ ?_⟩
  have val := eq (a+i) (by omega)
  rw [middle _ (by omega) (by omega),Nat.add_sub_cancel_left] at val
  exact val

def stepEdge (w : ℕ → V) (j : ℕ) := s(w j,w (j+1))

def keep {d : ℕ} (r : I → ℕ → V) (z : I × Fin d) := stepEdge (r z.1) z.2.val

def restrict (r : I → ℕ → V) (d : ℕ) :=
  fromEdgeSet (Set.range (@keep V I d r))

theorem restrict_spec {r : I → ℕ → V} {d : ℕ}
    (good : ∀ i, Unique G (r i) d) :
    restrict r d ≤ G ∧ (restrict r d).edgeSet = Set.range (@keep V I d r) ∧
    ∀ i, Unique (restrict r d) (r i) d := by
  have inside : Set.range (@keep V I d r) ⊆ G.edgeSet := by
    rintro _ ⟨⟨i,j⟩,rfl⟩
    exact (good i).steps j j.isLt
  have sub : restrict r d ≤ G := by
    intro x y e
    exact inside ((fromEdgeSet_adj _).mp e).1
  have edges : (restrict r d).edgeSet = Set.range (@keep V I d r) := by
    ext z
    induction z using Sym2.inductionOn with
    | _ x y =>
      rw [mem_edgeSet,restrict,fromEdgeSet_adj]
      exact ⟨And.left,fun t ↦ ⟨t,((mem_edgeSet _).mp (inside t)).ne⟩⟩
  refine ⟨sub,edges,fun i ↦ ⟨?_,?_⟩⟩
  · intro j hj
    rw [← mem_edgeSet,edges]
    exact ⟨(i,⟨j,hj⟩),rfl⟩
  · intro q m h
    exact (good i).shortest q m (fun j hj ↦ sub (h j hj))

theorem endpoints {r : I → ℕ → V} {d : ℕ} (hd : 0 < d)
    (good : ∀ i, Unique G (r i) d) (inj : Function.Injective (@keep V I d r)) :
    Function.Injective (fun i ↦ s(r i 0, r i d)) := by
  intro i j e
  rcases Sym2.eq_iff.mp e with ⟨a,b⟩|⟨a,b⟩
  · have eq := ((good j).shortest _ _ (good i).steps a b le_rfl).2
    have t : keep r (i,⟨0,hd⟩) = keep r (j,⟨0,hd⟩) := by
      exact Sym2.eq_iff.mpr (.inl ⟨eq 0 (by omega),eq 1 hd⟩)
    exact congrArg Prod.fst (inj t)
  · have rev : Steps G (fun x ↦ r j (d-x)) d := by
      intro x hx
      have t := ((good j).steps (d-(x+1)) (by omega)).symm
      rw [show d-(x+1)+1=d-x by omega] at t
      exact t
    have eq := ((good i).shortest _ _ rev a.symm (by simpa using b.symm) le_rfl).2
    have t : keep r (i,⟨0,hd⟩) = keep (d := d) r (j,⟨d-1,by omega⟩) := by
      apply Sym2.eq_iff.mpr
      right
      change r i 0 = r j (d-1+1) ∧ r i 1 = r j (d-1)
      rw [Nat.sub_add_cancel hd]
      exact ⟨a,(eq 1 hd).symm⟩
    exact congrArg Prod.fst (inj t)
end Segments
