import SubsetFT
/- Standalone review witness for ICALP L462–472 and L500–514.
Route and tree proof templates adapted from SubsetFT.Overlap and Disjoint. -/
namespace SubsetFT.Check18
open Select Review Std Scale
set_option maxRecDepth 5000
set_option maxHeartbeats 3000000
abbrev V := Fin 8
-- s = 0, x = 1, y = 2, z = 3, t = 4, o = 5, p = 6, b = 7.
def weight (u v : V) : Nat :=
  if (u,v) ∈ ([(0,1),(1,2),(3,5),(4,5),(3,6),(4,7)] : Edges 8) then 1
  else if u = 2 ∧ (v = 3 ∨ v = 4) then 3
  else if u = 1 ∧ (v = 5 ∨ v = 6) then 4
  else if u = 0 ∧ v = 6 then 6 else 0
def wt (u v : V) := weight u v + weight v u
def edge (u v : V) := 0 < wt u v
instance (u v : V) : Decidable (edge u v) := by unfold edge; infer_instance
def parent (v : V) : V := [0,0,1,2,2,1,1,4][v.val]!
def row (v : V) : List V := [[],[1],[1,2],[1,2,3],[1,2,4],[1,5],[1,6],[1,2,4,7]][v.val]!
theorem graph : MetricSymm edge wt ∧ Positive edge wt ∧ ∀ u, ¬edge u u := by
  unfold MetricSymm Symm Positive
  decide

variable {A : Type} [Zero A] [Add A] [LE A] [Scale A]
variable {w : Cost 8 A} {H : Rel 8} {s t : V} {l : List V}

def Good (H : Rel 8) (d : V → Nat) (p : V → List V) :=
  ∀ u v, H u v → d v ≤ d u + wt u v ∧
    (d v = d u + wt u v → p v = p u ++ [v])

theorem tight {d : V → Nat} {p : V → List V} (h : Good H d p)
    {b : Nat} (r : route H wt t s l b) :
    d t ≤ d s+b ∧ (d t = d s+b → p t = p s ++ l) := by
  induction l generalizing s b with
  | nil => obtain ⟨rfl,rfl⟩ := r; simp
  | cons u l ih =>
    obtain ⟨e,b,r,rfl⟩ := r
    obtain ⟨a,k⟩ := h _ _ e
    obtain ⟨c,g⟩ := ih r
    refine ⟨by omega,fun eq => ?_⟩
    rw [g (by omega),k (by omega)];simp

def distance (v : V) : Nat := [0,1,2,5,5,5,5,6][v.val]!
theorem grades : Good edge distance row := by unfold Good;decide

omit [LE A] [Scale A] in
theorem walkOf (w : Cost 8 A) (ok : ∀ e, e ∈ steps s l → H e.1 e.2)
    (last : (s::l).getLast? = some t) : ∃ a, route H w t s l a := by
  induction l generalizing s with
  | nil => exact ⟨0,by simpa using last,rfl⟩
  | cons u l ih =>
    obtain ⟨_,q⟩ := ih (s:=u) (fun e h => ok e (List.mem_cons_of_mem _ h)) last
    exact ⟨_,ok (s,u) List.mem_cons_self,_,q,rfl⟩

theorem rows : ∀ v, (0::row v).getLast? = some v ∧
    ∀ e, e ∈ steps 0 (row v) → edge e.1 e.2 ∧ parent e.2 = e.1 := by decide

theorem realize (v : V) : Walk edge wt 0 v (distance v) := by
  have h : ∀ v : V, v ≠ 0 → (parent v).val < v.val ∧ edge (parent v) v ∧
      distance v = distance (parent v)+wt (parent v) v := by decide
  generalize eq : v.val = j
  induction j using Nat.strongRecOn generalizing v with
  | ind j ih =>
    by_cases hz : v = 0
    · subst v;exact .nil
    obtain ⟨sm,e,q⟩ := h _ hz
    rw [q]
    exact .step (ih _ (by omega) _ rfl) e

theorem chosen (pos : Positive edge w) (proj : projects edge wt w) (t : V) :
    Pick edge w 0 t (row t) := by
  obtain ⟨_,p⟩ := walkOf (H:=edge) w (fun _ h => ((rows t).2 _ h).1) (rows t).1
  obtain ⟨l,a,r,best⟩ := existsPick pos (list_to_walk p)
  obtain ⟨b,q,m⟩ := proj (fun _ _ e => e) r best
  obtain ⟨le,eq⟩ := tight grades q
  have k := m.2 (realize t)
  have z : distance 0 = 0 := rfl
  have same : row t = l := eq (by omega)
  rw [same]
  exact ⟨a,r,best⟩

theorem inTree (pos : Positive edge w) (proj : projects edge wt w) (t : V) :
    Pick (tree edge parent) w 0 t (row t) := by
  obtain ⟨a,q,m⟩ := chosen pos proj t
  have r : route (tree edge parent) w t 0 (row t) a :=
    routeOn q (fun _ _ e => (rows t).2 _ (stepsMem e))
  exact survive (fun _ _ e => e.1) ⟨a,q,m⟩ r

theorem out (pos : Positive edge w) (proj : projects edge wt w) :
    Out edge (tree edge parent) w 0 := by
  refine ⟨fun _ _ e => e.1,?_⟩
  intro t a best
  obtain ⟨b,q,m⟩ := chosen pos proj t
  rw [best.unique m]
  exact list_to_walk (routeOn q (fun _ _ e => (rows t).2 _ (stepsMem e)))

def anc (x y : V) := x ∈ 0::row y
instance (x y : V) : Decidable (anc x y) := by unfold anc; infer_instance

theorem ancestors (pos : Positive edge w) (proj : projects edge wt w) :
    Below edge w 0 parent = anc := by
  funext x y
  apply propext
  constructor
  · rintro ⟨_,b,_,q,m⟩
    clear m
    have child : ∀ u v : V, edge u v → parent v = u → ∀ z, anc z u → anc z v := by decide
    induction q with
    | nil => exact (show ∀ z, anc z z by decide) _
    | step _ e ih => exact child _ _ e.1 e.2 _ ih
  intro mem
  obtain ⟨a,r,b⟩ := chosen pos proj y
  have rt : route (tree edge parent) w y 0 (row y) a :=
    routeOn r (fun _ _ e => (rows y).2 _ (stepsMem e))
  obtain ⟨i,j,p,q,rfl⟩ := Draw.through rt mem
  exact ⟨_,_,b.left (p.mono (fun _ _ e => e.1)) (q.mono (fun _ _ e => e.1)),q,b⟩

def belowSize (x : V) := ((List.finRange 8).filter fun t => decide (anc x t)).length
def damaged := cut edge (.vertex 1)
def alt (v : V) : Nat := [0,0,10,7,9,8,6,10][v.val]!
def via (v : V) : List V := [[],[],[6,3,2],[6,3],[6,3,5,4],[6,3,5],[6],[6,3,5,4,7]][v.val]!
def path : List V := [0,6,3,5,4]

theorem after (pos : Positive edge w) (proj : projects edge wt w) :
    Pick damaged w 0 4 [6,3,5,4] := by
  have check : Good damaged alt via := by unfold Good damaged cut live; decide
  have a : damaged 0 6 := by unfold damaged cut live; decide
  have b : damaged 6 3 := by unfold damaged cut live; decide
  have c : damaged 3 5 := by unfold damaged cut live; decide
  have e : damaged 5 4 := by unfold damaged cut live; decide
  obtain ⟨k,d,r,g⟩ := existsPick (w:=w) (G:=damaged) (fun _ _ f => pos f.1)
    (.step (.step (.step (singleArc a) b) c) e)
  obtain ⟨m,q,o⟩ := proj (cutSub _ _) r g
  obtain ⟨le,eq⟩ := tight check q
  have ub : m ≤ 9 := o.2 (.step (.step (.step (singleArc a) b) c) e)
  have a0 : alt 0 = 0 := rfl
  have a4 : alt 4 = 9 := rfl
  have same : [6,3,5,4] = k := eq (by omega)
  rw [same]
  exact ⟨d,r,g⟩

def group (v : V) : V := if v = 3 ∨ v = 5 ∨ v = 6 then v else 7
def Q : List V := [0,1,2,4,7]
def region (v : V) := anc 1 v ∧ ¬anc 2 v ∧ v ≠ 1
instance (v : V) : Decidable (region v) := by unfold region; infer_instance

theorem partition :
    Q.Nodup ∧ (∀ v, (v ∈ Q ↔ anc v 7) ∧ (v ∈ Q ↔ group v = 7) ∧
      (v ∉ Q → (v = 3 ∨ v = 5 ∨ v = 6) ∧ belowSize v = 1)) ∧
    (∀ u v, edge u v → parent v = u → group u ≠ group v → 2*belowSize v ≤ belowSize u) ∧
    Next anc 1 2 7 ∧ ¬ LCA anc 1 4 7 := by
  refine ⟨by simp [Q],by decide,by decide,?_,?_⟩
  · unfold Next; decide
  · unfold LCA; decide

/-- Global offshoot endpoints 6 and 5 enclose 3 in the lower subtree.
The proper crossing from 0 to 3 only has 6 in its open middle. -/
theorem badRule :
    (∀ v : V, (¬anc 1 v ↔ v = 0) ∧ (anc 2 v ↔ v ∈ ([2,3,4,7] : List V)) ∧
      (region v ↔ v = 5 ∨ v = 6)) ∧
    path.filter (fun v => decide (¬anc 1 v)) = [0] ∧
    path.filter (fun v => decide (anc 2 v)) = [3,4] ∧
    path.filter (fun v => decide (region v)) = [6,5] ∧
    path = [0] ++ [6,3,5] ++ [4] ∧
    ¬(∀ v ∈ ([6,3,5] : List V), region v) ∧
    ¬(∀ v ∈ ([0,6,3,5] : List V), ¬anc 1 v ∨ region v) ∧
    path = [0] ++ [6] ++ [3,5,4] ∧ region 6 ∧
    path.tail.length ≤ 8/([0,4] : List V).length := by decide

theorem witness :
    ∃ (B : Type) (_ : Zero B) (_ : Add B) (_ : LE B) (_ : Scale B) (W : Cost 8 B),
    Positive edge W ∧ MetricSymm edge W ∧ projects edge wt W ∧ Unique edge W ∧
    Out edge (tree edge parent) W 0 ∧ Below edge W 0 parent = anc ∧
    Pick edge W 0 4 [1,2,4] ∧ Pick damaged W 0 4 [6,3,5,4] ∧
    ∀ k, Pick damaged W 0 4 k → k = [6,3,5,4] := by
  obtain ⟨B,z,add,le,sc,W,p,sy,pr,un,_⟩ := theorem11 graph.2.1
  exact ⟨B,z,add,le,sc,W,p,sy graph.1,pr,un,out p pr,ancestors p pr,
    chosen p pr 4,after p pr,fun _ h => only un (cutSub _ _) h (after p pr)⟩
end SubsetFT.Check18

namespace SubsetFT.Compare26
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {n : Nat}
variable {G : Rel n} {w : Cost n A}

/-- L797–799, in the growing-target regime. One graph for all desired
accuracy factors k whose explicit threshold is met, for both fault types. -/
theorem growing (nn : Nonnegative G w) (s : Fin n) (S : Hit.V n) (nd : S.Nodup) :
    ∃ H : Rel n, ∃ D : Edges n, Covers true H D ∧
      Preserves G H w (rootPairs s S) (General true) ∧
      ∀ k : Nat, (k*182)^4 < S.length → (k*D.length)^4 < n^6*S.length^4 := by
  obtain ⟨H,D,c,d,h⟩ := Directed.theorem10 nn s S nd
  refine ⟨H,D,c,h,?_⟩
  intro k large
  have pn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) s.isLt
  have ps := Nat.lt_of_le_of_lt (Nat.zero_le _) large
  rw [Nat.mul_pow]
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ d)
  have lt := Nat.mul_lt_mul_of_pos_left large
    (Nat.mul_pos (Nat.pow_pos (n:=6) pn) (Nat.pow_pos (n:=3) ps))
  rw [Nat.mul_pow] at lt
  rw [Nat.pow_succ S.length 3]
  exact lt_of_eq_of_lt (by ac_rfl) (lt_of_lt_of_eq lt (by ac_rfl))

/-- The estimate alone cannot imply a vanishing ratio for one fixed
target. These are numerical data, with no graph lower bound claimed. -/
theorem fixed (r : Nat) :
    let N := r^2
    let m := r^3
    m^4 ≤ 91^4*N^6*1^3 ∧ ¬m^4 < N^6*1^4 := by
  intro N m
  have eq : m^4 = N^6 := by unfold m N; rw [← Nat.pow_mul,← Nat.pow_mul]
  simp only [eq,Nat.one_pow,Nat.mul_one]
  exact ⟨Nat.le_mul_of_pos_left _ (by decide),Nat.lt_irrefl _⟩
end SubsetFT.Compare26
