import PathDiscrepancy.Tables
import PathDiscrepancy.ArcPaths
import PathDiscrepancy.Shortcuts
import PathDiscrepancy.Keys

/- §10. Keep just the in-to-out orientation of each selected column.
   A forward and a backward query together see that column exactly once. -/
namespace PathDiscrepancy.SharpDirected
open Ordered Finset
variable {V : Type*}

def orient (e : V × V) : (V × Bool) × (V × Bool) := ((e.1,false),(e.2,true))

theorem inj : Function.Injective (orient (V := V)) :=
  Function.LeftInverse.injective (g := readEdge) (fun _ => rfl)

theorem alongPair {p : List (V × Bool)} {E : Finset (V × V)}
    (ch : p.IsChain (adj E)) {e : (V × Bool) × (V × Bool)} (m : e ∈ pairs p) :
    adj E e.1 e.2 := by
  induction p using List.twoStepInduction with
  | nil | singleton => simp [pairs] at m
  | cons_cons x y t _ ih =>
    obtain ⟨h,k⟩ := List.isChain_cons_cons.mp ch
    rcases List.mem_cons.mp m with rfl|z
    · exact h
    exact ih y k z

theorem reversePair (e : (V × Bool) × (V × Bool)) (p : List (V × Bool)) :
    e ∈ pairs p.reverse ↔ e.swap ∈ pairs p := by
  rw [pair_mem,pair_mem]
  constructor <;> intro h <;> simpa using h.reverse

theorem noBoth {p : List (V × Bool)} (nd : p.Nodup) (e : V × V)
    (h : orient e ∈ pairs p) (k : (orient e).swap ∈ pairs p) : False := by
  have inject {s : List ((V × Bool) × (V × Bool))} (n : (s.map Edges.key).Nodup)
      {a b} (ha : a ∈ s) (hb : b ∈ s) (he : Edges.key a = Edges.key b) : a = b := by
    induction s with
    | nil => simp at ha
    | cons x t ih =>
      obtain ⟨f,g⟩ := List.nodup_cons.mp n
      rcases List.mem_cons.mp ha with rfl|u <;> rcases List.mem_cons.mp hb with rfl|v
      · rfl
      · exact (f (List.mem_map.mpr ⟨_,v,he.symm⟩)).elim
      · exact (f (List.mem_map.mpr ⟨_,u,he⟩)).elim
      exact ih g u v
  have eq := inject (Edges.simple nd) h k (by simp [Edges.key])
  exact Bool.false_ne_true (congrArg (fun z => z.1.2) eq)

variable [DecidableEq V]
theorem add {p : List (V × Bool)} {E : Finset (V × V)} (ch : p.IsChain (adj E))
    (nd : p.Nodup) (Y : Finset (V × V)) (c : ((V × Bool) × (V × Bool)) → Bool) :
    linearAnswer Y ((pairs p).toFinset.image readEdge) (c ∘ orient) =
      linearAnswer (Y.image orient) (pairs p).toFinset c +
      linearAnswer (Y.image orient) (pairs p.reverse).toFinset c := by
  unfold linearAnswer
  rw [sum_image inj.injOn,sum_image inj.injOn,← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  have eq : e ∈ (pairs p).toFinset.image readEdge ↔
      orient e ∈ pairs p ∨ (orient e).swap ∈ pairs p := by
    simp only [mem_image,List.mem_toFinset]
    constructor
    · rintro ⟨⟨⟨x,s⟩,⟨y,t⟩⟩,h,rfl⟩
      have ne : s ≠ t := bipartite E _ _ (alongPair ch h)
      cases s <;> cases t
      · contradiction
      · exact .inl h
      · exact .inr h
      contradiction
    rintro (h|h)
    · exact ⟨_,h,rfl⟩
    exact ⟨_,h,rfl⟩
  simp only [incidence,eq,List.mem_toFinset,reversePair,Function.comp_apply]
  by_cases h : orient e ∈ pairs p
  · have no : (orient e).swap ∉ pairs p := noBoth nd e h
    simp [h,no]
  simp [h]

variable [Fintype V] {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
def Table (R : Type*) [Field R] [LinearOrder R] (a : V → V → Prop) (n B : ℕ) :=
  ∃ (w : V × V → R) (T : V → V → List (V × V)),
    (∀ e ∈ Directed.oriented a, 0 < w e) ∧
    (∀ x y, Directed.UniqueShortest (Directed.oriented a) w x (T x y) y) ∧
    lowerWitness univ (Directed.oriented a) (fun e : V × V => (T e.1 e.2).toFinset) n B

theorem transfer {G : Finset (V × V)} {l : V → ℕ} {n B : ℕ} (h : SplitTable R G l n B) :
    Table R (graph G l) n (16*B) := by
  obtain ⟨w,T,pos,ws,ht,_,Y,sub,hard⟩ := h
  have sys : Shortcuts.System (graph G l) w T :=
    ⟨fun x y => (Ordered.symm _ x y).mp,ws,pos,ht⟩
  refine ⟨fun e => w e.1 e.2,fun x y => pairs (T x y),
    fun _ m => pos _ _ (Directed.arc_iff.mp m),
    fun x y => Directed.shortest_arcs pos (ht x y),Y.image orient,?_,?_⟩
  · intro e m
    obtain ⟨z,hz,rfl⟩ := mem_image.mp m
    exact Directed.arc_iff.mpr ⟨rfl,sub hz⟩
  intro c
  obtain ⟨⟨x,y⟩,_,big⟩ := hard (c ∘ orient)
  change n ≤ B * (linearAnswer Y ((pairs (T x y)).toFinset.image readEdge) (c ∘ orient)).natAbs^4 at big
  rw [add (ht x y).1.2.2 (ht x y).2.1,← sys.rev x y] at big
  let A := fun i j => linearAnswer (Y.image orient) (pairs (T i j)).toFinset c
  have bound (i j) (le : (A x y).natAbs + (A y x).natAbs ≤ 2*(A i j).natAbs) :
      n ≤ 16*B*(A i j).natAbs^4 := by
    apply big.trans
    apply (Nat.mul_le_mul_left B (Nat.pow_le_pow_left
      ((Int.natAbs_add_le (A x y) (A y x)).trans le) 4)).trans
    rw [mul_pow]
    exact le_of_eq (by ring)
  rcases le_total (A x y).natAbs (A y x).natAbs with le|le
  · exact ⟨(y,x),mem_univ _,bound y x (by omega)⟩
  exact ⟨(x,y),mem_univ _,bound x y (by omega)⟩

end PathDiscrepancy.SharpDirected
