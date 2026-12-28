import RestorableShortestPaths.DirectedLayer

namespace RestorableShortestPaths.DirectedLayer
variable {V : Type*} [Fintype V]

noncomputable def arcs (G : Graph V) (h : V → ℕ) (f : ℕ) (π : Family V) (S : Finset V) :
    Finset (Arc V) := by
  classical
  exact Finset.univ.filter fun a => ∃ s ∈ S, ∃ t F, Legal G h F ∧ F.length≤f ∧
    Joined G h F s t ∧ a ∈ π F s t

theorem mem_arcs {G : Graph V} {h : V → ℕ} {f : ℕ} {π : Family V} {S : Finset V} {a : Arc V} :
    a ∈ arcs G h f π S ↔ ∃ s ∈ S, ∃ t F, Legal G h F ∧ F.length≤f ∧
      Joined G h F s t ∧ a ∈ π F s t := by classical simp [arcs]

/-- The directed output uses actual ordered arcs; after a fault it contains
a globally shortest directed route whenever the destination is reachable. -/
def Preserves (G : Graph V) (h : V → ℕ) (f : ℕ) (S : Finset V) (A : Finset (Arc V)) : Prop :=
  (∀ a ∈ A, G.adj a.1 a.2 ∧ Up h a) ∧
  ∀ F, Legal G h F → F.length≤f → ∀ s ∈ S, ∀ t, Joined G h F s t →
    ∃ p, Path G h F s t p ∧ (∀ a ∈ p, a ∈ A) ∧ ∀ q, Path G h F s t q → p.length ≤ q.length

theorem preserves {G : Graph V} {h : V → ℕ} {f : ℕ} {π : Family V} (pr : Properties G h f π)
    (S : Finset V) : Preserves G h f S (arcs G h f π S) := by
  constructor
  · intro a ha
    obtain ⟨s,_,t,F,hF,hb,hj,hm⟩ := mem_arcs.mp ha
    have hh := (pr.hit hF hb hj).1
    exact ⟨hh.1.mem_adj hm,hh.2.1 a hm⟩
  · intro F hF hb s hs t hj
    obtain ⟨hp,hmin⟩ := pr.hit hF hb hj
    exact ⟨_,hp,fun a ha => mem_arcs.mpr ⟨s,hs,t,F,hF,hb,hj,ha⟩,hmin⟩

end RestorableShortestPaths.DirectedLayer

namespace RestorableShortestPaths.AppendixTree.Lower
open Comb DirectedLayer
variable {ds : List ℕ} {σ χ : ℕ}

def directedFaults (i : Fin σ) (p : Leaf ds) : Route (Point ds σ χ) :=
  ((failures p).map (arcIn i)).map Prod.swap

theorem same_deletion {V : Type*} (G : Graph V) (F : Route V) : G.without (F.map Prod.swap)=G.without F := by
  ext s t
  simp only [Graph.without_adj,List.forall_mem_map]
  apply and_congr_right
  intro _
  apply forall₂_congr
  intro a ha
  have hs : SameEdge a.swap (s,t) ↔ SameEdge a (s,t) := by simp [SameEdge,or_comm]
  exact not_congr hs

theorem directed_legal (i : Fin σ) (p : Leaf ds) : Legal (graph ds σ χ) level (directedFaults i p) := by
  have hv := lift_valid (χ := χ) i _ (failures_valid p)
  constructor
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact (graph ds σ χ).symm (hv _ hb)
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hd
    have hs := label_edges p _ (List.mem_map_of_mem (f:=edgeOf) hw)
    obtain ⟨_,h1,h2⟩ := hs
    change (bound p w.reverse).val.length=(bound p w.reverse.tail).val.length+1
    change w.reverse ∈ support ds at h1
    change w.reverse.tail ∈ support ds at h2
    rw [forget_bound p h1,forget_bound p h2]
    have hn : w.reverse ≠ [] := by simpa using labels_nonempty p w hw
    cases eq : w.reverse with
    | nil => contradiction
    | cons a r => rfl

theorem witness_dir (i : Fin σ) (p : Leaf ds) (x : Fin χ) :
    Path (graph ds σ χ) level (directedFaults i p) (inside i (root p)) (outside x) (toTarget i p x) := by
  apply (physical (directed_legal i p)).mpr
  have hw := toTarget_walk i p x
  constructor
  · simpa only [directedFaults,same_deletion] using hw
  · apply (increasing_iff (fun ha => step_level ha) (hw.mono ((graph ds σ χ).without_sub _))).mpr
    simp [level,inside,outside,target_length]

theorem directed_exact (σ χ : ℕ) (seed : Leaf ds) :
    let G := graph ds σ χ
    let S := sources σ χ seed
    let f := ds.length
    S.card=σ ∧ ∃ π, Properties G level f π ∧
      Preserves G level f S (arcs G level f π S) ∧ σ*ds.prod*χ ≤ (arcs G level f π S).card := by
  classical
  intro G S f
  obtain ⟨E,M,ρ,hg,hr,hs,hc,_⟩ := generator ds σ χ f
  let π := select G level ρ
  have gr : Graded G level := fun h => step_level h
  have pr := properties gr hr hc hs hg.setIndexed
  refine ⟨sources_card seed,π,pr,preserves pr S,?_⟩
  let key : Pairs ds σ χ → Arc (Point ds σ χ) := fun z => (inside z.1 (tip (leafOf z.2.1)),outside z.2.2)
  have inj : Function.Injective key := fun a b h => bridge_injective (congrArg undirected h)
  have included (a : Pairs ds σ χ) : key a ∈ arcs G level f π S := by
    obtain ⟨i,w,x⟩ := a
    let p := leafOf w
    let F := directedFaults (χ := χ) i p
    have lv := directed_legal (χ := χ) i p
    have budget : F.length≤f := by simpa [F,directedFaults,failures,f] using actual_fault_budget p
    have hj : Joined G level F (inside i (root p)) (outside x) := ⟨_,witness_dir i p x⟩
    refine mem_arcs.mpr ⟨inside i (root p),Finset.mem_image.mpr
      ⟨i,Finset.mem_univ _,congrArg (inside i) (root_eq seed p)⟩,outside x,F,lv,budget,hj,?_⟩
    have hu := ((physical lv).mp (witness_dir i p x)).1.reach
    have hopt := (hg F lv.1 budget).hit hu
    have hforced := forced i p x (M:=M) (E:=E) (r:=ρ F (inside i (root p)) (outside x))
      (by simpa only [F,directedFaults,same_deletion] using hopt)
    rw [show π F (inside i (root p)) (outside x)=_ from (selected gr hr lv budget hj).1]
    exact hforced.mem
  have hh := Finset.card_le_card (show Finset.univ.image key ⊆ arcs G level f π S by
    intro z hz
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hz
    exact included a)
  rw [Finset.card_image_of_injective _ inj] at hh
  simpa [Pairs,terminals_card,Nat.mul_assoc] using hh

/-- Directed half of Theorem 27, for the graph with ordered arcs oriented up
one layer. All legal directed failures, sources, targets and surviving
distances are included. No reverse arc has to fail along with a legal arc. -/
theorem theorem27_directed (σ f t : ℕ) (ht : 2 ≤ t) :
    let ds := widths t f
    let A := 2^f
    let χ := σ*(f+1)*t^A
    let n := Fintype.card (Point ds σ χ)
    let G := graph ds σ χ
    let S := sources σ χ (firstLeaf (t := t) (by omega) f)
    χ ≤ n ∧ n ≤ 2*χ ∧ S.card=σ ∧ ∃ π, Properties G level f π ∧
      Preserves G level f S (arcs G level f π S) ∧
      n^(2*A-1)*σ ≤ (4*(f+1)*(arcs G level f π S).card)^A := by
  intro ds A χ n G S
  obtain ⟨lo,hi,_,_⟩ := theorem27_undirected σ f t ht
  obtain ⟨cnt,π,pr,ps,hm⟩ := directed_exact σ χ (firstLeaf (t := t) (show 1 ≤ t by omega) f)
  simp only [widths_length] at pr ps hm
  refine ⟨lo,hi,cnt,π,pr,ps,?_⟩
  let a := A-1
  have hA : A=a+1 := by have h := Nat.two_pow_pos f; dsimp [A,a]; omega
  have prod : (widths t f).prod=t^a := widths_product t f
  rw [prod] at hm
  have hχ : χ=σ*(f+1)*t^(a+1) := congrArg (fun k => σ*(f+1)*t^k) hA
  have res := power_lower σ (f+1) t a χ n _ (by omega) hχ hi hm
  rw [hA,show 2*(a+1)-1=2*a+1 by omega]
  exact res

end RestorableShortestPaths.AppendixTree.Lower
