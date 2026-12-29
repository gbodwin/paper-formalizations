import GreedyShortcuts.OptimalChainCover

/-! The split network for maximum-coverage disjoint chains. Each original
vertex has an entry, an exit, a bypass, and a private unit-capacity mark. -/
namespace GreedyShortcuts.ChainCoverFlow

open DirectedPaths CanonicalSegments
open LinearDistancePreservers.ConsistentTiebreaking
open SimpleGraph Finset

inductive Place where
  | entry | bypass | mark | exit
  deriving DecidableEq

private def placeEquiv : Place ≃ Fin 4 where
  toFun
    | .entry => 0
    | .bypass => 1
    | .mark => 2
    | .exit => 3
  invFun i := match i.val with
    | 0 => .entry
    | 1 => .bypass
    | 2 => .mark
    | _ => .exit
  left_inv a := by cases a <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype Place := Fintype.ofEquiv (Fin 4) placeEquiv.symm

inductive Vertex (V : Type*) where
  | source | part (v : V) (place : Place) | sink
  deriving DecidableEq

private def vertexEquiv (V : Type*) : Vertex V ≃ (V × Place) ⊕ Bool where
  toFun
    | .source => .inr true
    | .part v a => .inl (v,a)
    | .sink => .inr false
  invFun
    | .inl (v,a) => .part v a
    | .inr true => .source
    | .inr false => .sink
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ⟨v,a⟩ | b
    · rfl
    · cases b <;> rfl

instance {V : Type*} [Fintype V] : Fintype (Vertex V) :=
  Fintype.ofEquiv ((V × Place) ⊕ Bool) (vertexEquiv V).symm

theorem vertex_count (V : Type*) [Fintype V] :
    Fintype.card (Vertex V) = 4*Fintype.card V+2 := by
  rw [Fintype.card_congr (vertexEquiv V),Fintype.card_sum,Fintype.card_prod,
    Fintype.card_congr placeEquiv]
  simp [Nat.mul_comm]

namespace Vertex
variable {V : Type*}

def entry (v : V) : Vertex V := .part v .entry
def exit (v : V) : Vertex V := .part v .exit
def mark (v : V) : Vertex V := .part v .mark
def bypass (v : V) : Vertex V := .part v .bypass

def asMark : Vertex V → Option V
  | .part v .mark => some v
  | _ => none

@[simp] theorem asMark_eq_some {x : Vertex V} {v : V} :
    x.asMark = some v ↔ x = mark v := by
  cases x with
  | part u a => cases a <;> simp [asMark, mark]
  | source | sink => simp [asMark, mark]

end Vertex

variable {V : Type*}

def edge (G : V → V → Prop) : Vertex V → Vertex V → Prop
  | .source, .sink | .source, .part _ .entry | .part _ .exit, .sink => True
  | .part u .entry, .part v .bypass | .part u .bypass, .part v .exit => u = v
  | .part u .entry, .part v .mark | .part u .mark, .part v .exit => u = v
  | .part u .exit, .part v .entry => u ≠ v ∧ G u v
  | _, _ => False

def markInput (x y : Vertex V) : Prop :=
  ∃ v, x = Vertex.entry v ∧ y = Vertex.mark v

def markOutput (x y : Vertex V) : Prop :=
  ∃ v, x = Vertex.mark v ∧ y = Vertex.exit v

noncomputable def capacity (G : V → V → Prop) (k : ℕ) (x y : Vertex V) : ℕ := by
  classical
  exact if edge G x y then if markInput x y ∨ markOutput x y then 1 else k else 0

noncomputable def cost (x y : Vertex V) : ℤ := by
  classical
  exact if markInput x y then -1 else 0

@[simp] theorem edge_source_entry (G : V → V → Prop) (v : V) :
    edge G .source (Vertex.entry v) := trivial

@[simp] theorem edge_exit_sink (G : V → V → Prop) (v : V) :
    edge G (Vertex.exit v) .sink := trivial

@[simp] theorem edge_into_mark (G : V → V → Prop) (x : Vertex V) (v : V) :
    edge G x (Vertex.mark v) ↔ x = Vertex.entry v := by
  cases x with
  | part u a => cases a <;> simp [edge, Vertex.mark, Vertex.entry]
  | source | sink => simp [edge, Vertex.mark, Vertex.entry]

@[simp] theorem edge_out_of_mark (G : V → V → Prop) (x : Vertex V) (v : V) :
    edge G (Vertex.mark v) x ↔ x = Vertex.exit v := by
  cases x with
  | part u a => cases a <;> simp [edge, Vertex.mark, Vertex.exit, eq_comm]
  | source | sink => simp [edge, Vertex.mark, Vertex.exit]

@[simp] theorem no_edge_into_source (G : V → V → Prop) (x : Vertex V) :
    ¬ edge G x .source := by
  cases x with
  | part u a => cases a <;> simp [edge]
  | source | sink => simp [edge]

@[simp] theorem no_edge_out_of_sink (G : V → V → Prop) (x : Vertex V) :
    ¬ edge G .sink x := by
  cases x with
  | part u a => cases a <;> simp [edge]
  | source | sink => simp [edge]

@[simp] theorem capacity_into_mark (G : V → V → Prop) (k : ℕ) (v : V) :
    capacity G k (Vertex.entry v) (Vertex.mark v) = 1 := by
  classical
  have h : markInput (Vertex.entry v) (Vertex.mark v) := ⟨v,rfl,rfl⟩
  simp [capacity,h]

@[simp] theorem capacity_out_of_mark (G : V → V → Prop) (k : ℕ) (v : V) :
    capacity G k (Vertex.mark v) (Vertex.exit v) = 1 := by
  classical
  have h : markOutput (Vertex.mark v) (Vertex.exit v) := ⟨v,rfl,rfl⟩
  simp [capacity,h]

private def stage : Place → ℕ
  | .entry => 0
  | .bypass => 1
  | .mark => 2
  | .exit => 3

private theorem stage_le (a : Place) : stage a ≤ 3 := by
  cases a <;> decide

/-- Packed identifiers for the source, the four vertices per input vertex,
and the sink, in that order. -/
def compactIndex (n : ℕ) : Vertex (Fin n) → Fin (4*n+2)
  | .source => ⟨0,by omega⟩
  | .part v a => ⟨1+4*v.val+stage a,by have := v.isLt; have := stage_le a; omega⟩
  | .sink => ⟨4*n+1,by omega⟩

theorem compactIndex_injective (n : ℕ) : Function.Injective (compactIndex n) := by
  intro x y h
  have he := congrArg Fin.val h
  cases x <;> cases y <;> simp only [compactIndex] at he
  all_goals try rfl
  all_goals try (exfalso; omega)
  all_goals rename_i v a
  all_goals try (have := v.isLt; have := stage_le a; exfalso; omega)
  rename_i u b
  have hu := stage_le a
  have hv := stage_le b
  have hval : v.val = u.val := by omega
  have hstage : stage a = stage b := by omega
  have h := Fin.ext hval
  subst u
  cases a <;> cases b <;> simp_all [stage]

theorem compactIndex_bijective (n : ℕ) : Function.Bijective (compactIndex n) :=
  (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨compactIndex_injective n,by rw [vertex_count,Fintype.card_fin,Fintype.card_fin]⟩

theorem compactIndex_edge_forward {n : ℕ} {G : Fin n → Fin n → Prop}
    (htop : ∀ u v, u≠v → G u v → u<v) {x y : Vertex (Fin n)} (he : edge G x y) :
    compactIndex n x<compactIndex n y := by
  cases x with
  | source =>
    cases y with
    | source => exact he.elim
    | sink => change 0<4*n+1; omega
    | part v a => change 0<1+4*v.val+stage a; omega
  | sink => exact (no_edge_out_of_sink G _ he).elim
  | part u a =>
    cases y with
    | source => exact (no_edge_into_source G _ he).elim
    | sink =>
      have hu := u.isLt
      have ha := stage_le a
      change 1+4*u.val+stage a<4*n+1
      omega
    | part v b =>
      cases a <;> cases b <;> simp only [edge] at he <;> try contradiction
      all_goals try (subst v; simp [compactIndex,stage])
      have hlt : u.val < v.val := htop u v he.1 he.2
      change 1+4*u.val+3<1+4*v.val+0
      omega

/-- Decode only the marked private vertex from a packed split index. -/
def compactMark (n : ℕ) (i : Fin (4*n+2)) : Option (Fin n) :=
  if h : i.val%4=3 then some ⟨i.val/4,by have := i.isLt; omega⟩ else none

@[simp] theorem compactMark_index (n : ℕ) (x : Vertex (Fin n)) :
    compactMark n (compactIndex n x)=x.asMark := by
  cases x with
  | source => rfl
  | sink => simp [compactMark,compactIndex,Vertex.asMark]
  | part v a =>
    have hr : (compactIndex n (.part v a)).val%4=3 ↔ a=.mark := by
      cases a <;> simp [compactIndex,stage] <;> omega
    by_cases he : a=.mark
    · subst a
      simp only [compactMark,dite_eq_left (hr.mpr rfl),Vertex.asMark,Option.some.injEq]
      apply Fin.ext
      change (1+4*v.val+2)/4=v.val
      omega
    · simp only [compactMark,dite_eq_right (hr.not.mpr he)]
      cases a <;> simp_all [Vertex.asMark]

variable [Fintype V] [DecidableEq V]

private noncomputable def ancestors (G : V → V → Prop) (v : V) : Finset V := by
  classical
  exact univ.filter (fun u => Reachable G u v)

private theorem ancestors_lt_of_edge {G : V → V → Prop} (hG : Acyclic G)
    {u v : V} (hne : u ≠ v) (h : G u v) : (ancestors G u).card < (ancestors G v).card := by
  classical
  have hv : v ∉ ancestors G u := by
    intro hv
    exact hne ((acyclic_iff_reachable_antisymm G).mp hG u v (reachable_edge h)
      (mem_filter.mp hv).2)
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  exact ⟨fun w hw => mem_filter.mpr ⟨mem_univ _,
      reachable_trans (mem_filter.mp hw).2 (reachable_edge h)⟩,
    fun he => hv (he.symm ▸ (mem_filter.mpr ⟨mem_univ _, reachable_refl G v⟩))⟩

/-- A bounded rank for the mathematical network. A topological order from
the input can instead be used by a program. -/
noncomputable def rank (G : V → V → Prop) : Vertex V → ℕ
  | .source => 0
  | .part v place => 1 + 4*(ancestors G v).card + stage place
  | .sink => 4*(Fintype.card V+1)+1

omit [DecidableEq V] in
theorem rank_le_sink (G : V → V → Prop) (x : Vertex V) :
    rank G x ≤ rank G .sink := by
  cases x with
  | source | sink => simp [rank]
  | part v a =>
    have ha := stage_le a
    have hv := Finset.card_le_univ (ancestors G v)
    simp only [rank]
    omega

theorem rank_lt_of_edge {G : V → V → Prop} (hG : Acyclic G)
    {x y : Vertex V} (h : edge G x y) : rank G x < rank G y := by
  cases x with
  | source =>
    cases y with
    | source => exact False.elim (no_edge_into_source G _ h)
    | sink => simp [rank]
    | part v a => simp [rank, Nat.add_assoc]
  | sink => exact False.elim (no_edge_out_of_sink G y h)
  | part u a =>
    cases y with
    | source => exact False.elim (no_edge_into_source G _ h)
    | sink =>
      have ha := stage_le a
      have hu := Finset.card_le_univ (ancestors G u)
      simp only [rank]
      omega
    | part v b =>
      cases a <;> cases b <;> simp only [edge] at h <;> try contradiction
      all_goals try (subst v; simp [rank, stage])
      have hp := ancestors_lt_of_edge hG h.1 h.2
      simp only [rank, stage]
      omega

theorem split_acyclic {G : V → V → Prop} (hG : Acyclic G) : Acyclic (edge G) := by
  have hwalk {x y : Vertex V} (p : DWalk x y) (hp : Allowed (edge G) p) :
      rank G x + p.length ≤ rank G y := by
    induction p with
    | nil => simp
    | @cons x z y h q ih =>
      obtain ⟨he,hq⟩ := (allowed_cons _ h q).mp hp
      have hl := rank_lt_of_edge hG he
      have ht := ih hq
      simp only [Walk.length_cons]
      omega
  intro x p hp
  have hh := hwalk p hp
  omega

private def projects (G : V → V → Prop) : Vertex V → Vertex V → Prop
  | .source, _ | _, .sink => True
  | .part u _, .part v _ => Reachable G u v
  | _, _ => False

private theorem projects_refl (G : V → V → Prop) (x : Vertex V) : projects G x x := by
  cases x <;> simp [projects, reachable_refl]

private theorem projects_trans {G : V → V → Prop} {x y z : Vertex V}
    (hxy : projects G x y) (hyz : projects G y z) : projects G x z := by
  cases x <;> cases y <;> cases z <;> simp [projects] at *
  exact reachable_trans hxy hyz

private theorem projects_of_edge {G : V → V → Prop} {x y : Vertex V}
    (h : edge G x y) : projects G x y := by
  cases x <;> cases y <;> simp only [projects] at * <;> try trivial
  all_goals try exact (no_edge_into_source G _ h).elim
  rename_i u a v b
  cases a <;> cases b <;> dsimp [edge] at h <;> try contradiction
  all_goals try (subst v; exact reachable_refl G u)
  exact reachable_edge h.2

theorem reachable_projects {G : V → V → Prop} {u v : V} {a b : Place}
    (h : Reachable (edge G) (.part u a) (.part v b)) : Reachable G u v := by
  have propagate {x y : Vertex V} (p : DWalk x y) (hp : Allowed (edge G) p) :
      projects G x y := by
    induction p with
    | nil => exact projects_refl _ _
    | cons ha q ih =>
      obtain ⟨hh,hq⟩ := (allowed_cons _ ha q).mp hp
      exact projects_trans (projects_of_edge hh) (ih hq)
  obtain ⟨p,hp⟩ := h
  exact propagate p hp

end GreedyShortcuts.ChainCoverFlow
