import SubsetFT.Overlap
namespace SubsetFT.Overlap
open Select Review Std Scale
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A]
variable {w : Cost 7 A}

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

def belowSize (x : V) := ((List.finRange 7).filter fun t => decide (anc x t)).length
def first : List V := [0,1,2,5,6]
def second : List V := [3,4]

/-- Two genuine tree paths. Removing the first leaves exactly the
subtree rooted at 3. Its attachment is light even relative to its parent. -/
theorem partition :
    first.Nodup ∧ second.Nodup ∧
    (∀ x : V, (x ∈ first ↔ label x = 6) ∧ (x ∈ second ↔ label x = 4) ∧
      (x ∈ first ∨ x ∈ second) ∧ (x ∈ first ↔ anc x 6) ∧
      (x ∈ second ↔ anc 3 x) ∧ (x ∈ second → anc x 4)) ∧
    (∀ u v : V, (u,v) ∈ (steps 0 first.tail ++ steps 3 second.tail) → edge u v ∧ parent v = u) ∧
    (∀ u v, edge u v → parent v = u → label u ≠ label v → u = 2 ∧ v = 3) ∧
    edge 2 3 ∧ parent 3 = 2 ∧ 2*belowSize 3 ≤ belowSize 2 ∧ 2*belowSize 3 ≤ 7 := by
  refine ⟨by simp [first],by simp [second],by decide,by decide,by decide,by decide⟩

theorem partitionSize (pos : Positive edge w) (proj : projects edge wt w) (x : V) :
    (branch edge w 0 parent x).length = belowSize x := by
  unfold belowSize branch
  congr 1
  apply List.filter_congr
  intro t _
  simp only [ancestors pos proj]

/-- Lines 544–561 fail when replacement paths are vertex lists. The same
one-edge replacement belongs to both heavy-path classes for terminal 4. -/
theorem overlap (pos : Positive edge w) (proj : projects edge wt w) :
    let X := fun x z => label x = z
    let F := Record edge w 0 parent [0,4] X 4
    Out edge (tree edge parent) w 0 ∧
    2*(branch edge w 0 parent 3).length ≤ (branch edge w 0 parent 2).length ∧
    (6 : V) ≠ 4 ∧ F 6 [4] ∧ F 4 [4] ∧
    ([4] : List V).length ≤ 7/([0,4] : List V).length := by
  intro X F
  have p := chosen pos proj 4
  have same := ancestors pos proj
  refine ⟨out pos proj,?_,by decide,?_,?_,by decide⟩
  · rw [partitionSize pos proj,partitionSize pos proj];decide
  · refine ⟨by decide,1,row 4,rfl,?_,?_,p,after pos proj _ (.inl rfl),by decide⟩
    · rw [same];decide
    · rw [same];unfold LCA;decide
  · refine ⟨by decide,3,row 4,rfl,?_,?_,p,after pos proj _ (.inr rfl),by decide⟩
    · rw [same];decide
    · rw [same];unfold LCA;decide

theorem notDisjoint :
    ∃ (B : Type) (_ : Zero B) (_ : Add B) (_ : LE B) (_ : Scale B) (W : Cost 7 B),
    Positive edge W ∧ MetricSymm edge W ∧ projects edge wt W ∧ Unique edge W ∧
    (∀ H, Sub H edge → Consistent (Pick H W)) ∧ Out edge (tree edge parent) W 0 ∧
    ¬ (∀ i j : V, i ≠ j → ∀ l : List V, l.length ≤ 7/([0,4] : List V).length →
       Record edge W 0 parent [0,4] (fun x z => label x = z) 4 i l →
       ¬Record edge W 0 parent [0,4] (fun x z => label x = z) 4 j l) := by
  obtain ⟨B,z,ad,le,sc,W,p,sy,proj,un,c⟩ := theorem11 graph.2.1
  obtain ⟨o,_,ne,a,b,len⟩ := overlap p proj
  exact ⟨B,z,ad,le,sc,W,p,sy graph.1,proj,un,c,o,fun no => no 6 4 ne [4] len a b⟩
end SubsetFT.Overlap
