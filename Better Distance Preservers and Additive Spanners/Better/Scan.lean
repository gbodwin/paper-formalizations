import Better.Matrix
namespace Better.Matrix
open Delete Finset
variable {n : ℕ} {A : Edges (Fin n)} {M : Array Bool}

abbrev Probe (n : ℕ) := Arc n × Bool
structure State (n : ℕ) where
  reached : Finset (Fin n)
  doneRows : Finset (Fin n)
  trace : List (Probe n)
  profile : List Bool

def keys (s : State n) : List (Arc n) :=
  ((List.finRange n).filter (fun u => decide (u ∈ s.reached ∧ u ∉ s.doneRows))) ×ˢ List.finRange n

def ask (M : Array Bool) (p : Arc n) : Probe n := (p, read M p.1 p.2)
def hits (t : List (Probe n)) : Finset (Fin n) :=
  ((t.filter Prod.snd).map fun q => q.1.2).toFinset

def advance (M : Array Bool) (y : Fin n) (s : State n) : State n :=
  let t := (keys s).map (ask M)
  let R := s.reached ∪ hits t
  ⟨R,s.reached,s.trace ++ t,s.profile ++ [decide (y ∈ R)]⟩

def scan (M : Array Bool) (x y : Fin n) (k : ℕ) : State n :=
  (List.range k).foldl (fun s _ => advance M y s)
    ⟨{x},∅,[],[decide (y = x)]⟩

theorem scan_succ (M : Array Bool) (x y : Fin n) (k : ℕ) :
    scan M x y (k+1) = advance M y (scan M x y k) := by
  simp [scan,List.range_succ]

theorem mem_keys (s : State n) (u v : Fin n) :
    (u,v) ∈ keys s ↔ u ∈ s.reached ∧ u ∉ s.doneRows := by
  simp [keys,List.mem_product,List.mem_finRange]

theorem nodup_keys (s : State n) : (keys s).Nodup :=
  ((List.nodup_finRange n).filter _).product (List.nodup_finRange n)

theorem mem_hits (h : Models M A) (s : State n) (v : Fin n) :
    v ∈ hits ((keys s).map (ask M)) ↔
      ∃ u ∈ s.reached, u ∉ s.doneRows ∧ (graph A).Adj u v := by
  simp only [hits,List.mem_toFinset,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨_,⟨⟨⟨u,w⟩,hu,rfl⟩,bit⟩,rfl⟩
    obtain ⟨m,d⟩ := (mem_keys _ _ _).mp hu
    exact ⟨u,m,d,(h.lookup u w).mp bit⟩
  rintro ⟨u,m,d,adj⟩
  exact ⟨ask M (u,v),⟨⟨(u,v),(mem_keys _ _ _).mpr ⟨m,d⟩,rfl⟩,(h.lookup u v).mpr adj⟩,rfl⟩

/-- The query log stores the actual replies used by the traversal. -/
structure Sound (A : Edges (Fin n)) (x y : Fin n) (k : ℕ) (s : State n) : Prop where
  reach : s.reached = front A x k
  prefixRows : s.doneRows ⊆ s.reached
  closed : ∀ u ∈ s.doneRows, ∀ v, (graph A).Adj u v → v ∈ s.reached
  distinct : (s.trace.map Prod.fst).Nodup
  rows : ∀ u v, (u,v) ∈ s.trace.map Prod.fst ↔ u ∈ s.doneRows
  correct : ∀ q ∈ s.trace, q.2 = true ↔ (graph A).Adj q.1.1 q.1.2
  profile : s.profile = (List.range (k+1)).map fun i => decide (y ∈ front A x i)

theorem extend_reach {s : State n} {x y : Fin n} {k : ℕ} (h : Models M A)
    (hs : Sound A x y k s) : (advance M y s).reached = front A x (k+1) := by
  ext v
  rw [front_step,← hs.reach]
  simp only [advance,mem_union,mem_hits h,mem_filter,mem_univ,true_and]
  constructor
  · rintro (hv|⟨u,hu,_,adj⟩)
    · exact Or.inl hv
    exact Or.inr ⟨u,hu,adj⟩
  rintro (hv|⟨u,hu,adj⟩)
  · exact Or.inl hv
  by_cases d : u ∈ s.doneRows
  · exact Or.inl (hs.closed _ d _ adj)
  exact Or.inr ⟨u,hu,d,adj⟩

theorem advance_sound {s : State n} {x y : Fin n} {k : ℕ} (h : Models M A)
    (hs : Sound A x y k s) : Sound A x y (k+1) (advance M y s) := by
  have reach := extend_reach h hs
  have indices : (advance M y s).trace.map Prod.fst = s.trace.map Prod.fst ++ keys s := by
    simp [advance,List.map_map,Function.comp_def,ask]
  refine ⟨reach,subset_union_left,?_,?_,?_,?_,?_⟩
  · intro u hu v adj
    rw [reach,front_step,← hs.reach]
    simp only [mem_filter,mem_univ,true_and]
    exact Or.inr ⟨u,hu,adj⟩
  · rw [indices,List.nodup_append]
    refine ⟨hs.distinct,nodup_keys _,?_⟩
    rintro ⟨u,v⟩ t _ key rfl
    exact ((mem_keys _ _ _).mp key).2 ((hs.rows _ _).mp t)
  · intro u v
    rw [indices,List.mem_append,hs.rows,mem_keys]
    change _ ↔ u ∈ s.reached
    exact ⟨fun p => p.elim (fun d => hs.prefixRows d) And.left,
      fun m => or_iff_not_imp_left.mpr (fun d => ⟨m,d⟩)⟩
  · intro q hq
    rcases List.mem_append.mp hq with old|new
    · exact hs.correct _ old
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp new
    exact h.lookup p.1 p.2
  · change s.profile ++ [decide (y ∈ (advance M y s).reached)] = _
    rw [hs.profile,reach,List.range_succ (n := k+1),List.map_append]
    rfl

theorem scan_sound (h : Models M A) (x y : Fin n) (k : ℕ) :
    Sound A x y k (scan M x y k) := by
  induction k with
  | zero =>
    refine ⟨rfl,by simp [scan],by simp [scan],by simp [scan],by simp [scan],
      by simp [scan],?_⟩
    simp [scan,front]
  | succ k ih => rw [scan_succ]; exact advance_sound h ih

theorem scan_bound (h : Models M A) (x y : Fin n) (k : ℕ) :
    (scan M x y k).trace.length ≤ n^2 := by
  have d := (scan_sound h x y k).distinct
  have t := card_le_univ ((scan M x y k).trace.map Prod.fst).toFinset
  simpa [List.toFinset_card_of_nodup d,Arc,sq] using t

theorem queried (h : Models M A) (x y u v : Fin n) :
    (u,v) ∈ (scan M x y n).trace.map Prod.fst ↔ (graph A).Reachable x u := by
  rw [(scan_sound h x y n).rows]
  cases n with
  | zero => exact Fin.elim0 x
  | succ k =>
    rw [scan_succ]
    change u ∈ (scan M x y k).reached ↔ _
    rw [(scan_sound h x y k).reach,front_iff]
    constructor
    · exact fun le => SimpleGraph.reachable_of_edist_ne_top (ne_top_of_le_ne_top (by simp) le)
    intro hr
    obtain ⟨w,path⟩ := hr.exists_isPath
    have l := path.length_lt
    rw [Fintype.card_fin] at l
    exact w.edist_le.trans (ENat.natCast_le_natCast.mpr (by omega))
end Better.Matrix
