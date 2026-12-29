import SpannerExec.Readback
open Finset
namespace WA.Exec.Two
variable {V : Type} [LinearOrder V] [Fintype V] {N : Network V} {x y r : V}
local notation "n" => Fintype.card V

/-- Test the shortest-path equality against the final distance table. -/
def tight (N : Network V) (T : Table V) (x y : V) : Bool :=
  match lookup T x, lookup T y with
  | some a, some b => decide (N.w s(x,y) + b.cost ≤ a.cost)
  | _, _ => false

def nextSet (N : Network V) (T : Table V) (x : V) :=
  univ.filter fun y => s(x,y) ∈ N.E ∧ tight N T x y = true

def branch (N : Network V) (T : Table V) (x : V) : Ed V :=
  (pick (fun _ => 0) (nextSet N T x) 1).image fun y => s(x,y)

def tree (N : Network V) (r : V) : Ed V :=
  let T := rows N N.E r n
  univ.biUnion (branch N T)

theorem branch_spec (N : Network V) (T : Table V) (x : V) :
    branch N T x ⊆ N.E ∧ #(branch N T x) ≤ 1 ∧
    ∀ z ∈ nextSet N T x, ∃ y, s(x,y) ∈ branch N T x ∧ tight N T x y = true := by
  obtain ⟨sub,sz,best⟩ := pick_spec (fun _ => 0) (nextSet N T x) 1
  refine ⟨?_,card_image_le.trans sz,?_⟩
  · intro e he
    obtain ⟨y,hy,rfl⟩ := mem_image.mp he
    exact (mem_filter.mp (sub hy)).2.1
  intro z hz
  have pos : 0 < #(pick (fun _ => 0) (nextSet N T x) 1) := by
    by_cases h : z ∈ pick (fun _ => 0) (nextSet N T x) 1
    · exact card_pos.mpr ⟨z,h⟩
    rw [(best z hz h).1]
    decide
  obtain ⟨y,hy⟩ := card_pos.mp pos
  exact ⟨y,mem_image_of_mem _ hy,(mem_filter.mp (sub hy)).2.2⟩

theorem tight_iff (hx : Reach N.real x r) (hy : Reach N.real y r) :
    tight N (rows N N.E r n) x y = true ↔
      N.real.w s(x,y) + dist N.real y r ≤ dist N.real x r := by
  obtain ⟨a,ha,_⟩ := complete (F := N.E) (exactRoute hx)
  obtain ⟨b,hb,_⟩ := complete (F := N.E) (exactRoute hy)
  rw [← (original ha).1,← (original hb).1]
  unfold shortest at ha hb
  rw [tight,ha,hb]
  simp only [decide_eq_true_eq]
  change N.w s(x,y) + b.cost ≤ a.cost ↔
    (N.w s(x,y):ℝ) + (b.cost:ℝ) ≤ (a.cost:ℝ)
  rw [← Rat.cast_add,Rat.cast_le]

theorem step_exists (hx : Reach N.real x r) (hne : x ≠ r) :
    ∃ y, s(x,y) ∈ tree N r ∧ N.real.w s(x,y) + dist N.real y r ≤ dist N.real x r := by
  obtain ⟨_,_,_,p⟩ := geodesic ∅ hx
  generalize eq : dist N.real x r = a at p
  cases p with
  | nil => exact (hne rfl).elim
  | @step _ z _ _ _ _ _ e q =>
    have hz : Reach N.real z r := ⟨_,q.use q.sub⟩
    have key : z ∈ nextSet N (rows N N.E r n) x :=
      mem_filter.mpr ⟨mem_univ _,e,(tight_iff hx hz).mpr (by linarith [q.lower])⟩
    obtain ⟨sub,_,sel⟩ := branch_spec N (rows N N.E r n) x
    obtain ⟨y,hy,t⟩ := sel z key
    have reach : Reach N.real y r :=
      ⟨_,(Can.edge (G := N.real) (sub hy) (sub hy)).rev.add (exactRoute hx)⟩
    exact ⟨y,mem_biUnion.mpr ⟨x,mem_univ _,hy⟩,(tight_iff hx reach).mp t |>.trans eq.le⟩

/-- One selected edge per reachable nonroot suffices, even with ties. -/
theorem tree_spec (N : Network V) (r : V) :
    tree N r ⊆ N.E ∧ #(tree N r) ≤ n ∧
    ∀ x, Reach N.real x r → Can N.real (tree N r) x r (dist N.real x r) := by
  have sub : tree N r ⊆ N.E := by
    intro e he
    obtain ⟨x,_,h⟩ := mem_biUnion.mp he
    exact (branch_spec N _ x).1 h
  refine ⟨sub,?_,?_⟩
  · unfold tree
    apply card_biUnion_le.trans
    simpa using sum_le_sum (s := (univ : Finset V))
      (fun x _ => (branch_spec N (rows N N.E r n) x).2.1)
  intro x reach
  classical
  by_contra hx
  let bad := univ.filter fun y => Reach N.real y r ∧ ¬ Can N.real (tree N r) y r (dist N.real y r)
  obtain ⟨u,hu,minu⟩ := exists_min_image bad (fun y => dist N.real y r)
    ⟨x,mem_filter.mpr ⟨mem_univ _,reach,hx⟩⟩
  obtain ⟨ru,fail⟩ := (mem_filter.mp hu).2
  apply fail
  by_cases h : u = r
  · subst u
    obtain ⟨_,_,_,p⟩ := geodesic (tree N r) ru
    exact (Can.refl ..).weaken p.nn
  obtain ⟨v,e,le⟩ := step_exists ru h
  have good : Can N.real (tree N r) v r (dist N.real v r) := by
    by_contra hv
    have rv : Reach N.real v r :=
      ⟨_,(Can.edge (G := N.real) (sub e) (sub e)).rev.add (exactRoute ru)⟩
    have := minu v (mem_filter.mpr ⟨mem_univ _,rv,hv⟩)
    linarith [N.real.pos _ (sub e)]
  exact ((Can.edge (G := N.real) (sub e) e).add good).weaken le

def forest (N : Network V) (R : Finset V) : Ed V := R.biUnion (tree N)

theorem forest_spec (N : Network V) (R : Finset V) :
    forest N R ⊆ N.E ∧ #(forest N R) ≤ #R*n ∧
    ∀ r ∈ R, ∀ x, Reach N.real x r → Can N.real (forest N R) x r (dist N.real x r) := by
  refine ⟨?_,card_biUnion_le.trans ?_,?_⟩
  · intro e he
    obtain ⟨r,_,h⟩ := mem_biUnion.mp he
    exact (tree_spec N r).1 h
  · simpa using sum_le_sum (s := R) (fun r _ => (tree_spec N r).2.1)
  intro r hr x h
  exact ((tree_spec N r).2.2 x h).mono (fun _ he => mem_biUnion.mpr ⟨r,hr,he⟩)

end WA.Exec.Two
