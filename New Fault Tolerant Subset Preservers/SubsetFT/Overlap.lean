import SubsetFT.RandomRectangle
namespace SubsetFT.Overlap
open Select Review Std Scale
abbrev V := Fin 7
def parent (v : V) := if v = 5 then (2 : V) else v-1
def edge (u v : V) := (v ≠ 0 ∧ parent v = u) ∨ (u ≠ 0 ∧ parent u = v) ∨
  (u = 0 ∧ v = 4) ∨ (u = 4 ∧ v = 0)
instance (u v : V) : Decidable (edge u v) := by unfold edge; infer_instance
def wt (u v : V) := if (u = 0 ∧ v = 4) ∨ (u = 4 ∧ v = 0) then 5 else 1
def row (v : V) : List V :=
  [[],[1],[1,2],[1,2,3],[1,2,3,4],[1,2,5],[1,2,5,6]][v.val]!
def label (v : V) : V := if v = 3 ∨ v = 4 then 4 else 6
theorem graph : MetricSymm edge wt ∧ Positive edge wt ∧ ∀ u, ¬edge u u := by
  unfold MetricSymm Symm Positive
  decide

variable {A : Type} [Zero A] [Add A] [LE A] [Scale A]
variable {w : Cost 7 A} {H : Rel 7} {s t : V} {l : List V}

def Good (H : Rel 7) (d : V → Nat) (p : V → List V) :=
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

def distance (v : V) := (row v).length
theorem grades : Good edge distance row := by unfold Good;decide

omit [LE A] [Scale A] in
theorem walkOf (w : Cost 7 A) (ok : ∀ e, e ∈ steps s l → H e.1 e.2)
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

def side (x v : V) : Nat := if x = 1 then (if v = 0 then 0 else 5)
    else (if v = 4 then 5 else 0)
def alt (v : V) : List V := if v = 4 then [4] else []

theorem after (pos : Positive edge w) (proj : projects edge wt w) (x : V)
    (hx : x = 1 ∨ x = 3) : Pick (cut edge (.vertex x)) w 0 4 [4] := by
  have check : ∀ z : V, z = 1 ∨ z = 3 →
      (∀ u v, edge u v ∧ u ≠ z ∧ v ≠ z → side z v ≤ side z u + wt u v ∧
        (side z v = side z u + wt u v → alt v = alt u ++ [v])) ∧
      side z 0 = 0 ∧ side z 4 = 5 ∧ (0 : V) ≠ z ∧ (4 : V) ≠ z := by decide
  obtain ⟨good,z,h,i,j⟩ := check x hx
  have e : cut edge (.vertex x) 0 4 := ⟨by decide,i,j⟩
  obtain ⟨l,a,r,best⟩ := existsPick (w:=w) (fun _ _ g => pos g.1) (singleArc e)
  obtain ⟨b,q,m⟩ := proj (cutSub _ _) r best
  obtain ⟨le,eq⟩ := tight (H:=cut edge (.vertex x)) (p:=alt) (d:=side x) good q
  have k : b ≤ 5 := m.2 (singleArc e)
  have same : [4] = l := eq (by omega)
  rw [same]
  exact ⟨a,r,best⟩
end SubsetFT.Overlap
