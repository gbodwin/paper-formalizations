prelude
import FixedSize
namespace Literal
open JointCover Fabric

theorem singleton_5_4 {V : Type} [DecidableEq V] (x : V) :
    (∀ (A : Type) (g : A → V × V) (D : List A),
      (∀ a ∈ D, (g a).1 = x ∧ (g a).2 = x) →
      ∃ r, Embeds g (Empty.elim : Empty → V × V) D [] 1 1 r) ∧
    (∀ H : List Empty, load (Empty.elim : Empty → V × V) H x = 0) := by
  constructor
  · intro A g D h
    refine ⟨fun _ => [],?_,fun e => e.elim⟩
    intro a ha
    obtain ⟨hl,hr⟩ := h a ha
    exact ⟨by rw [hl,hr]; exact .stay _,by simp,fun _ h => by contradiction⟩
  · rintro (_|⟨⟨⟩,_⟩)
    rfl

theorem bridge_5_7 {V E : Type} [DecidableEq V] [DecidableEq E]
    {phys : E → V × V} {G H : List E} {side : V → Bool}
    {bridge : E} {d c : Nat} (mem : bridge ∈ G)
    (cross : crosses side (phys bridge))
    (sole : ∀ e ∈ G, crosses side (phys e) → e = bridge)
    (sub : H ⊆ G) (hd : c < d) :
    [bridge] ⊆ G ∧ (∀ v, load phys [bridge] v ≤ 1) ∧
    (∀ R p, ¬ Routes phys phys [bridge] H d R c p) ∧
    (∀ l, ¬ AtMost phys (avoid H [bridge]) l (phys bridge)) := by
  refine ⟨by simpa,?_,?_,?_⟩
  · intro v
    simp [load,incident]
    split <;> decide
  · intro R p hp
    have h := cut_bound (cut := [bridge]) (side := side) hp (by simp)
      (by simpa) (fun e he hc => List.mem_singleton.mpr (sole e (sub he) hc))
    simp at h
    omega
  · rintro l ⟨w,hw,_,hs⟩
    obtain ⟨e,he,hc⟩ := crosses_trail hw cross
    obtain ⟨hm,hn⟩ := avoid_iff.mp (hs e he)
    exact hn (List.mem_singleton.mpr (sole e (sub hm) hc))

namespace Transit
abbrev Vertex := Bool × Bool × Nat
inductive Edge
  | fault (i : Nat)
  | enter (i j : Nat)
  | core (j : Nat)
  | leave (i j : Nat)
  deriving DecidableEq
open Edge

def phys : Edge → Vertex × Vertex
  | fault i => ((false,false,i),(true,false,i))
  | enter i j => ((false,false,i),(false,true,j))
  | core j => ((false,true,j),(true,true,j))
  | leave i j => ((true,true,j),(true,false,i))

def path (i j : Nat) := [enter i j,core j,leave i j]
def localGraph (i d : Nat) := fault i :: (List.range d).flatMap (path i)
def localPlan (i d : Nat) := (List.range d).map fun j => (fault i,path i j)
def H (m d : Nat) := (List.range m).flatMap fun i => localGraph i d
def F (m : Nat) := (List.range m).map fault
def cluster (i : Nat) (v : Vertex) := !v.2.1 && decide (v.2.2 = i)

def idx : Edge → Nat
  | fault i => i
  | enter _ j | core j | leave _ j => j

theorem local_routes (i d : Nat) :
    Routes phys phys [fault i] (localGraph i d) d 3 1 (localPlan i d) := by
  refine ⟨?_,?_,?_⟩
  · intro job hj
    obtain ⟨j,hj',rfl⟩ := List.mem_map.mp hj
    exact ⟨Trail.join (.step (enter i j)) (.join (.step (core j)) (.step (leave i j))),
      Nat.le_refl _,fun _ h => List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨j,hj',h⟩)⟩
  · intro e he
    obtain rfl := List.mem_singleton.mp he
    simp [localPlan,mapMass,hit,mconst]
  · intro a
    apply oneHit
    rw [used,localPlan,List.flatMap_map]
    change ((List.range d).flatMap (path i)).Nodup
    apply Grid.uniqJoin List.nodup_range idx
    · intro j; simp [path]
    · intro j x hx
      simp [path] at hx
      rcases hx with rfl|rfl|rfl <;> rfl

theorem disjoint_terminals (m : Nat) (v : Vertex) :
    mass (List.range m) (fun i => present (cluster i) v) ≤ 1 := by
  apply one_owner List.nodup_range (j := v.2.2)
  · intro i _
    unfold present; split <;> decide
  · intro i _ hi
    simp [present,cluster,hi]

theorem matching_load (m : Nat) (v : Vertex) : load phys (F m) v ≤ 1 := by
  rw [load,F,mapMass]
  apply one_owner List.nodup_range (j := v.2.2)
  · intro i _
    unfold incident; split <;> decide
  · intro i _ hi
    unfold incident
    split
    next h =>
      exfalso; apply hi
      rcases h with rfl|rfl <;> rfl
    next => rfl

theorem supported (m i : Nat) (hi : i < m) :
    restrictTo phys (cluster i) (F m) = [fault i] := by
  simp only [restrictTo,F,List.filter_map,Function.comp_def,inside,phys,cluster,
    Bool.not_false,Bool.true_and]
  have aux (l : List Nat) (hn : l.Nodup) (hm : i ∈ l) :
      l.filter (fun j => decide (j = i)) = [i] := by
    induction l with
    | nil => contradiction
    | cons z l ih =>
      obtain ⟨hz,ht⟩ := List.nodup_cons.mp hn
      by_cases he : z = i
      · subst z
        have h : l.filter (fun j => decide (j = i)) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro x hx
          simp [show x ≠ i from fun h => hz (h ▸ hx)]
        simp [h]
      · simp [he,ih ht ((List.mem_cons.mp hm).resolve_left (Ne.symm he))]
  change ((List.range m).filter (fun j => decide (j = i) && decide (j = i))).map fault = _
  simp only [Bool.and_self]
  rw [aux _ List.nodup_range (List.mem_range.mpr hi)]
  rfl

theorem retained (m d : Nat) : F m ⊆ H m d := by
  intro e he
  obtain ⟨i,h,rfl⟩ := List.mem_map.mp he
  exact List.mem_flatMap.mpr ⟨i,h,List.mem_cons_self⟩

theorem global_cut {m d a R c : Nat} {p : Plan Edge Edge}
    (hp : Routes phys phys (F m) (H m d) a R c p) :
    m*a ≤ (m+d)*c := by
  let cut := F m ++ (List.range d).map core
  have hn : (F m).Nodup := Grid.uniqMap List.nodup_range (by simp)
  have hc : ∀ e ∈ F m, crosses Prod.fst (phys e) := by
    intro e he
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp he
    exact Bool.false_ne_true
  have hb : ∀ e ∈ H m d, crosses Prod.fst (phys e) → e ∈ cut := by
    intro e he hcross
    obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp he
    rcases List.mem_cons.mp h with rfl|hz
    · exact List.mem_append_left _ (List.mem_map_of_mem hi)
    obtain ⟨j,hj,hz'⟩ := List.mem_flatMap.mp hz
    simp [path] at hz'
    rcases hz' with rfl|rfl|rfl
    · exact False.elim (hcross rfl)
    · exact List.mem_append_right _ (List.mem_map_of_mem hj)
    · exact False.elim (hcross rfl)
  simpa [cut,F] using cut_bound hp hn hc hb

theorem obstruction {m d a c : Nat} (h : 0 < m) (hd : d ≤ m)
    (hbad : 2*c < a) (R : Nat) (p : Plan Edge Edge) :
    ¬ Routes phys phys (F m) (H m d) a R c p := by
  intro hp
  have hh := Nat.le_trans (global_cut hp) (Nat.mul_le_mul_right c (by omega : m+d ≤ m*2))
  rw [Nat.mul_assoc] at hh
  exact Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_left hbad h) hh
end Transit
end Literal
