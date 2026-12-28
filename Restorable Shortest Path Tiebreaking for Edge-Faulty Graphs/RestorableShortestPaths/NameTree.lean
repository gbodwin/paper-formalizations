import RestorableShortestPaths.PreorderOffset
import RestorableShortestPaths.CoreProbe
import Mathlib.Data.List.Dedup

/-! # Building a BFS tree from the elected external identifier

The local input is the arbitrary numeric identifier, its equality test
against the elected number, and the list of incident ports. Each vertex
records the first pulse that reaches it. One exchange of levels determines
a parent port. A one-bit reply on each port identifies the children.
-/

namespace RestorableShortestPaths.Distributed.Preorder

open Local Discovery
variable {n H : Nat} {G : Graph (Fin n)} {P : Neighbors n} {o v : Fin n} {ids : Fin n → Nat}

def level (P : Neighbors n) (ids : Fin n → Nat) (leader H : Nat) (v : Fin n) :=
  (watch (fun t => pulse P (fun u => ids u == leader) t v) H).getD (H+1)

theorem arrived_named (hp : Input G P) (hi : Function.Injective ids) (r : Nat) (v : Fin n) :
    pulse P (fun u => ids u == ids o) r v = true ↔ ∃ p, Walk G v o p ∧ p.length ≤ r := by
  rw [pulse_iff hp]
  constructor
  · rintro ⟨u,p,hh,hl,he⟩
    obtain rfl := hi (beq_iff_eq.mp he)
    exact ⟨p,hh,hl⟩
  · rintro ⟨p,hh,hl⟩
    exact ⟨o,p,hh,hl,by simp⟩

theorem level_eq (hp : Input G P) (hi : Function.Injective ids) (range : Within G o H)
    {p : Route (Fin n)} (h : Shortest G v o p) : level P ids (ids o) H v = p.length := by
  obtain ⟨q,hq,hl⟩ := range v
  unfold level
  rw [watch_first _ ((h.min _ hq).trans hl) ((arrived_named hp hi ..).mpr ⟨p,h.walk,le_rfl⟩)
    (by intro j hj hh;obtain ⟨a,ha,le⟩ := (arrived_named hp hi ..).mp hh;exact hj.not_ge ((h.min _ ha).trans le))]
  rfl

def choose (P : Neighbors n) (h : Fin n → Nat) (v : Fin n) :=
  (P v).find? (fun u => decide (h u+1=h v))

theorem choice_port {h : Fin n → Nat} {u v : Fin n} (he : choose P h v = some u) :
    u ∈ P v ∧ h v = h u+1 :=
  ⟨List.mem_of_find?_eq_some he,(of_decide_eq_true (List.find?_some (p := fun u => decide (h u+1=h v)) he)).symm⟩

theorem parent_none (hp : Input G P) (hi : Function.Injective ids) (range : Within G o H) (v : Fin n) :
    choose P (level P ids (ids o) H) v = none ↔ v=o := by
  constructor
  · intro he
    obtain ⟨q,hq,_⟩ := range v
    obtain ⟨p,h⟩ := hq.reach.shortest
    cases p with
    | nil => exact h.walk.nil_eq
    | cons e p =>
      obtain ⟨u,y⟩ := e
      obtain ⟨rfl,ha,hw⟩ := h.walk.uncons
      have hv := level_eq hp hi range h
      have hy := level_eq hp hi range (h.right (Walk.single ha) hw)
      have hh := List.find?_eq_none.mp he y ((hp _ _).mpr ha)
      simp only [hv,hy,List.length_cons,decide_true] at hh
      contradiction
  · intro ve
    subst v
    apply List.find?_eq_none.mpr
    intro x _
    rw [level_eq hp hi range (Shortest.nil o)]
    simp

def children (P : Neighbors n) (par : Fin n → Option (Fin n)) (u : Fin n) :=
  ((P u).dedup).filter (fun v => par v == some u)

def build (hp : Input G P) (hi : Function.Injective ids) (range : Within G o H) : Tree (Fin n) where
  root := o
  depth := level P ids (ids o) H
  parent := choose P (level P ids (ids o) H)
  kids := children P (choose P (level P ids (ids o) H))
  nodup _ := (List.nodup_dedup _).filter _
  child u v := by
    simp only [children,List.mem_filter,List.mem_dedup,beq_iff_eq,and_iff_right_iff_imp]
    exact fun h => (hp _ _).mpr (G.symm ((hp _ _).mp (choice_port h).1))
  step _ _ h := (choice_port h).2
  top := parent_none hp hi range
  zero := level_eq hp hi range (Shortest.nil o)

theorem levels_bounded (hp : Input G P) (hi : Function.Injective ids) (range : Within G o H) :
    ∀ v, (build hp hi range).depth v ≤ H := by
  intro v
  obtain ⟨p,hw,hl⟩ := range v
  obtain ⟨q,hq⟩ := hw.reach.shortest
  exact (level_eq hp hi range hq).le.trans ((hq.min _ hw).trans hl)

end RestorableShortestPaths.Distributed.Preorder

