import ReachabilityPreservers.Width
namespace ReachabilityPreservers.Run
variable {I A : Type*} [DecidableEq I] {K : List I} {b : ℕ}
    {S : List (Row I A)} {r s : Row I A} {i : I}

structure Fit (K : List I) (b : ℕ) (r : Row I A) : Prop where
  t : Width b r.t
  c : Width b (r.b 0)
  axes : ∀ j ∈ K, Width b (slope j r)
  log : ∀ k, (∀ a, Width 0 (k a)) → Width b (r.z k)

def grow (b : ℕ) := inc (inc b)
theorem le_grow (b) : b ≤ grow b := (inc_le b).trans (inc_le _)
theorem Fit.weaken (h : Fit (i::K) b r) : Fit K (grow b) r :=
  ⟨h.t.advance.advance,h.c.advance.advance,
    fun _ m => (h.axes _ (List.mem_cons_of_mem _ m)).advance.advance,
    fun _ n => (h.log _ n).advance.advance⟩

theorem combined (h : Fit (i::K) b r) (g : Fit (i::K) b s) : Fit K (grow b) (combine i r s) := by
  have a := (g.axes i List.mem_cons_self).neg
  have c := h.axes i List.mem_cons_self
  refine ⟨(a.mul h.t).add (c.mul g.t),(a.mul h.c).add (c.mul g.c),?_,
    fun k m => (a.mul (h.log k m)).add (c.mul (g.log k m))⟩
  intro j m
  have e : slope j (combine i r s) = -slope i s*slope j r + slope i r*slope j s := by
    simp only [slope,combine]
    ring
  rw [e]
  exact (a.mul (h.axes j (List.mem_cons_of_mem _ m))).add (c.mul (g.axes j (List.mem_cons_of_mem _ m)))

theorem next_fit (h : ∀ u ∈ S, Fit (i::K) b u) :
    ∀ u ∈ project i S, Fit K (grow b) u := by
  intro u m
  rcases List.mem_append.mp m with e|e
  · exact (h _ (List.mem_filter.mp e).1).weaken
  obtain ⟨r,a,d⟩ := List.mem_flatMap.mp e
  obtain ⟨s,g,rfl⟩ := List.mem_map.mp d
  exact combined (h _ (positive.mp a).1) (h _ (negative.mp g).1)

theorem count_map (U T : List (Row I A)) (i : I) :
    (U.flatMap fun r => T.map (combine i r)).length = U.length*T.length := by
  induction U with
  | nil => simp
  | cons r U ih => rw [List.flatMap_cons,List.length_append,ih,List.length_map,
      List.length_cons,Nat.succ_mul,add_comm]

theorem row_count (i : I) (S : List (Row I A)) :
    (project i S).length ≤ S.length+S.length*S.length := by
  rw [project,List.length_append,count_map]
  exact Nat.add_le_add (List.length_filter_le _ _)
    (Nat.mul_le_mul (List.length_filter_le _ _) (List.length_filter_le _ _))

def peak {α : Type*} (f : α → ℕ) : List α → ℕ
  | [] => 0
  | x::xs => max (f x) (peak f xs)

theorem le_peak {α : Type*} (f : α → ℕ) {s : List α} {a : α} (h : a ∈ s) :
    f a ≤ peak f s := by
  induction s with
  | nil => contradiction
  | cons u v ih =>
    rw [peak]
    rcases List.mem_cons.mp h with rfl|m
    · exact le_max_left _ _
    exact (ih m).trans (le_max_right _ _)

def sizeOfRow (K : List I) (r : Row I A) :=
  max (Width.measure r.t) (max (Width.measure (r.b 0))
    (peak (fun j => Width.measure (slope j r)) K))

def inputWidth (P : Problem I A) := peak (sizeOfRow P.keys) P.start

theorem fits (P : Problem I A) : ∀ u ∈ P.start, Fit P.keys (inputWidth P) u := by
  intro u m
  have h := le_peak (sizeOfRow P.keys) m
  unfold sizeOfRow at h
  rw [max_le_iff,max_le_iff] at h
  refine ⟨(Width.measured _).mono h.1,(Width.measured _).mono h.2.1,?_,?_⟩
  · exact fun _ l => (Width.measured _).mono ((le_peak _ l).trans h.2.2)
  intro k w
  simp only [Problem.start,List.mem_append,List.mem_cons,List.mem_map] at m
  rcases m with (rfl|⟨_,_,rfl⟩)|⟨a,_,rfl⟩
  · exact Width.zero _
  · exact Width.zero _
  exact (w a).mono (Nat.zero_le _)

end ReachabilityPreservers.Run
