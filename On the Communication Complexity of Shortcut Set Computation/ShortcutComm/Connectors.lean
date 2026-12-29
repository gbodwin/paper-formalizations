import ShortcutComm.TwoHop
import ShortcutComm.Cover

/-! Algorithm 1. A single communicated subgraph suffices to select the
first reachable vertex on every sampled path, for every sampled source. -/

namespace ShortcutComm
namespace Connectors
noncomputable section
open PathBFS Protocol

variable {V : Type} {p : List V} {P : List (List V)} {x y : V} {G A B T : Graph V}

structure Data (G : Graph V) (P : List (List V)) (T : Graph V) : Prop where
  sound : T ≤ Reach G
  incoming : ∀ p ∈ P, ∀ v ∈ p, ∀ u, Reach G u v → Reach T u v
  outgoing : ∀ p ∈ P, ∀ u ∈ p, ∀ v, Reach G u v → Reach T u v

section
variable [Fintype V] [DecidableEq V]

def gather : List (List V) → Protocol (Graph V) (Graph V) (Graph V)
  | [] => done ⊥
  | p :: ps => (pathBFS p).bind fun t => (gather ps).map fun u => t ⊔ u

theorem gather_bits (P : List (List V)) (A B : Graph V) :
    (gather P).cost A B ≤ P.length * (16 * Fintype.card V * Nat.clog 2 (Fintype.card V + 1)) := by
  induction P with
  | nil => exact Nat.zero_le _
  | cons p ps ih =>
    simp only [gather,cost_bind,cost_map,List.length_cons,Nat.succ_mul ps.length]
    rw [Nat.add_comm]
    exact Nat.add_le_add ih (pathBFS_bits p A B)

theorem gather_spec (hp : ∀ p ∈ P, pathEdges p ≤ Reach (A ⊔ B)) :
    Data (A ⊔ B) P ((gather P).out A B) := by
  induction P with
  | nil => exact ⟨bot_le, by simp, by simp⟩
  | cons p ps ih =>
    have ho := (pathBFS_spec p A B).1
    have ht := ih (fun q hq => hp q (List.mem_cons_of_mem _ hq))
    simp only [gather,out_bind,out_map]
    refine ⟨sup_le (ho.sound (hp p List.mem_cons_self)) ht.sound, ?_, ?_⟩
    · intro q hq v hv u w
      rcases List.mem_cons.mp hq with he | hm
      · subst q; exact (ho.incoming v hv u w).mono le_sup_left
      · exact (ht.incoming q hm v hv u w).mono le_sup_right
    · intro q hq u hu v w
      rcases List.mem_cons.mp hq with he | hm
      · subst q; exact (ho.outgoing u hu v w).mono le_sup_left
      · exact (ht.outgoing q hm u hu v w).mono le_sup_right

end

open Classical in
def first (T : Graph V) (x : V) : List V → Option V
  | [] => none
  | u :: us => if Reach T x u then some u else first T x us

theorem first_sound {v : V} (he : first T x p = some v) : v ∈ p ∧ Reach T x v := by
  induction p with
  | nil => contradiction
  | cons u us ih =>
    rw [first] at he
    split at he
    · cases Option.some.inj he
      exact ⟨List.mem_cons_self,by assumption⟩
    · obtain ⟨h1,h2⟩ := ih he
      exact ⟨List.mem_cons_of_mem _ h1,h2⟩

theorem first_le (hc : p.Pairwise (Reach G)) (hy : y ∈ p) (hw : Reach T x y) :
    ∃ v, first T x p = some v ∧ Reach G v y := by
  induction p with
  | nil => simp at hy
  | cons u us ih =>
    obtain ⟨hu,hu'⟩ := List.pairwise_cons.mp hc
    rw [first]
    split
    · refine ⟨u,rfl,?_⟩
      rcases List.mem_cons.mp hy with he | hm
      · subst y; exact .refl _
      · exact hu _ hm
    · rename_i hn
      rcases List.mem_cons.mp hy with he | hm
      · subst y; contradiction
      · exact ih hu' hm

variable [DecidableEq V]

def link (T : Graph V) (x : V) (p : List V) : Edges V :=
  match first T x p with
  | none => ∅
  | some v => if v = x then ∅ else {(x,v)}

theorem link_card (T : Graph V) (x : V) (p : List V) : (link T x p).card ≤ 1 := by
  unfold link
  split
  · simp
  · split <;> simp

theorem link_sound (hs : T ≤ Reach G) (x : V) (p : List V) : rel (link T x p) ≤ Ahead G := by
  intro u v he
  unfold link at he
  split at he
  · exact False.elim (Finset.notMem_empty _ he)
  · rename_i z hz
    split at he
    · exact False.elim (Finset.notMem_empty _ he)
    · rename_i hn
      cases Finset.mem_singleton.mp he
      exact ⟨Ne.symm hn, (first_sound hz).2.lift hs⟩

theorem link_covers (hc : p.Pairwise (Reach G)) (hy : y ∈ p) (hw : Reach T x y) :
    ∃ v ∈ p, Within (rel (link T x p)) 1 x v ∧ Reach G v y := by
  obtain ⟨v,hv,he⟩ := first_le hc hy hw
  refine ⟨v,(first_sound hv).1,?_,he⟩
  rw [link,hv]
  by_cases h : v = x
  · subst v; exact ⟨0,by decide,.nil _⟩
  · simp only [h,↓reduceIte]
    exact ⟨1,le_rfl,.single (Finset.mem_singleton_self _)⟩

/-- The sampled paths are held in a list and the sampled vertices in a set. -/
def edges (T : Graph V) (R : Finset V) : List (List V) → Edges V
  | [] => ∅
  | p :: ps => (R.biUnion (fun x => link T x p)) ∪ edges T R ps

theorem fan_card (T : Graph V) (R : Finset V) (p : List V) :
    (R.biUnion (fun x => link T x p)).card ≤ R.card := by
  induction R using Finset.induction_on with
  | empty => simp
  | @insert x R hx ih =>
    rw [Finset.biUnion_insert, Finset.card_insert_of_notMem hx, Nat.add_comm R.card]
    exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add (link_card _ _ _) ih)

theorem edges_card (T : Graph V) (R : Finset V) (P : List (List V)) :
    (edges T R P).card ≤ P.length * R.card := by
  induction P with
  | nil => exact Nat.zero_le _
  | cons p ps ih =>
    rw [edges,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add (fan_card _ _ _) ih)

theorem edges_sound (hs : T ≤ Reach G) (R : Finset V) (P : List (List V)) :
    rel (edges T R P) ≤ Ahead G := by
  induction P with
  | nil => exact fun _ _ he => False.elim (Finset.notMem_empty _ he)
  | cons p ps ih =>
    rw [edges,rel_union]
    refine sup_le ?_ ih
    intro u v h
    obtain ⟨x,_,hx⟩ := Finset.mem_biUnion.mp h
    exact link_sound hs x p u v hx

theorem link_sub (T : Graph V) {R : Finset V} (hx : x ∈ R) (hp : p ∈ P) :
    link T x p ⊆ edges T R P := by
  induction P with
  | nil => simp at hp
  | cons q qs ih =>
    rw [edges]
    rcases List.mem_cons.mp hp with he | hm
    · subst q
      exact fun e h => Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨x,hx,h⟩)
    · exact Finset.Subset.trans (ih hm) Finset.subset_union_right

theorem Data.covers (h : Data G P T) {R : Finset V} (hx : x ∈ R) (hp : p ∈ P)
    (hc : p.Pairwise (Reach G)) (hy : y ∈ p) (w : Reach G x y) :
    ∃ v ∈ p, Within (rel (edges T R P)) 1 x v ∧ Reach G v y := by
  obtain ⟨v,hv,he,hw⟩ := link_covers hc hy (h.incoming p hp y hy x w)
  exact ⟨v,hv,he.mono (rel_mono (link_sub T hx hp)),hw⟩

end
end Connectors
end ShortcutComm
