import WeightedCosts
set_option autoImplicit false
namespace Bridge.Clean.Distance.Oracle36
open scoped Classical
open Online Offline Offline.Oracle

variable {R : Type} {s : Scale R} {f : Pair → R} {G H A D l m : Arcs} {C : Costs Nat}
  {d e : Pair} {x y z n p b k : Nat} {r t : Pair → Arcs}

def Feasible (H A : Arcs) (r : Pair → Arcs) :=
  ∀ d∈A, Simple H d.1 d.2 (r d)

def counts (H A : Arcs) (r : Pair → Arcs) : Arcs :=
  H.map (fun e => ((A.flatMap r).count e,0))

def packet (H A : Arcs) (r : Pair → Arcs) : Arcs :=
  (A.length,0)::(A++(H++counts H A r))

theorem freq (ok : Feasible H A r) (e : Pair) : (A.flatMap r).count e ≤ A.length := by
  induction A with
  | nil => simp
  | cons d A ih =>
    have bound := List.nodup_iff_count.mp (nodup (List.nodup_cons.mp
      (ok d (.head _)).2).2) e
    have rest := ih (fun _ i => ok _ (.tail _ i))
    rw [List.flatMap_cons,List.count_append,List.length_cons]
    omega

theorem same (ok : Feasible H A r) (other : Feasible H A t)
    (eq : counts H A r=counts H A t) : (A.flatMap r).Perm (A.flatMap t) := by
  have inside : ∀ l : Arcs, counts l A r=counts l A t →
      ∀ e∈l, (A.flatMap r).count e=(A.flatMap t).count e := by
    intro l
    induction l with
    | nil => simp
    | cons d l ih =>
      intro g e i
      obtain ⟨a,b⟩ := List.cons.inj g
      rcases List.mem_cons.mp i with rfl|h
      · exact (Prod.mk.inj a).1
      exact ih b _ h
  have zero : ∀ v, Feasible H A v → ∀ e, e∉H → (A.flatMap v).count e=0 := by
    intro v h e no
    apply List.count_eq_zero_of_not_mem
    intro i
    obtain ⟨d,j,k⟩ := List.mem_flatMap.mp i
    exact no ((h _ j).1.subset k)
  apply List.perm_iff_count.mpr
  intro e
  by_cases i : e∈H
  · exact inside H eq e i
  rw [zero r ok e i,zero t other e i]

theorem unpack {J B : Arcs} (eq : packet H A r=packet J B t) :
    A=B ∧ H=J ∧ counts H A r=counts J B t := by
  obtain ⟨len,rest⟩ := List.cons.inj eq
  obtain ⟨a,b⟩ := List.append_inj rest (Prod.mk.inj len).1
  have h := congrArg List.length b
  simp only [counts,List.length_append,List.length_map] at h
  exact ⟨a,List.append_inj b (by omega)⟩

theorem fits (ok : Feasible H A r) (g : Within H (List.range n)) (a : Within A (List.range n))
    (hn : 2≤n) (fit : A.length≤n*n) : Within (packet H A r) (List.range (n*n+1)) := by
  have le := Nat.mul_le_mul_left n (show 1≤n by omega)
  rw [Nat.mul_one] at le
  intro e i
  simp only [packet,counts,List.mem_cons,List.mem_append,List.mem_map] at i
  simp only [List.mem_range]
  rcases i with rfl|i|i|⟨e,j,rfl⟩
  · exact ⟨Nat.lt_succ_of_le fit,by simp⟩
  · have q := a _ i
    simp only [List.mem_range] at q
    omega
  · have q := g _ i
    simp only [List.mem_range] at q
    omega
  exact ⟨Nat.lt_succ_of_le (Nat.le_trans (freq ok _) fit),by simp⟩

def Reply (C : Costs Nat) (G : Arcs) (d : Pair) (v : Option Arcs) : Prop :=
  match v with
  | none => ¬Connect G d.1 d.2
  | some w => Min C G d.1 d.2 w ∧ Simple G d.1 d.2 w

def Exact36 (s : Scale R) (n p b : Nat) :=
  ∃ read : Decoder, ∀ (G D : Arcs) (f : Pair → R), G.Nodup → D.Nodup →
    Within G (List.range n) → Within D (List.range n) → D.length=p →
    attained s f G D → ∃ w∈Oracle.words b, ∀ d∈D, Reply (prices s f) G d (read w d)

theorem reconstruct (u : DenseScale s) (f : Pair → R) (subH : H⊆G)
    (ok : Feasible H A r) (opt : ∀ d∈A, Min (prices s f) G d.1 d.2 (r d))
    (other : Feasible H A t) (eq : counts H A r=counts H A t) (i : d∈A) :
    Reply (prices s f) G d (some (t d)) := by
  have h : ∀ q∈A, Path G q.1 q.2 (t q) :=
    fun q j => (other q j).1.change (fun _ a => subH ((other q j).1.subset a))
  have le : (prices s f).le (A.flatMap t) (A.flatMap r) := by
    rw [prices]
    change s.le _ _
    rw [permCost u f (same ok other eq)]
    exact s.refl _
  have v := individual (C:=prices s f) (r:=r) (t:=t)
    (fun q j => (opt q j).2 _ (h q j)) le i
  exact ⟨(opt d i).weaken (h d i) v,h d i,(other d i).2⟩

end Bridge.Clean.Distance.Oracle36
