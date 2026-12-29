import SubsetFT.Expected
namespace SubsetFT.Draw
open Std Scale Review Directed Sharp Rect Select
variable {n L : Nat} {s t u v z : Fin n} {G : Rel n} {U l : Hit.V n}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {w : Cost n A} {a : A}

theorem through (r : route G w t s l a) (mem : z ∈ s::l) : Through G w s t a z := by
  induction l generalizing a s with
  | nil =>
    obtain ⟨rfl,rfl⟩ := r
    have : z = s := by simpa using mem
    subst z;exact ⟨0,0,.nil,.nil,by rw [add_zero]⟩
  | cons x l ih =>
    rcases List.mem_cons.mp mem with rfl|h
    · exact ⟨0,_,.nil,list_to_walk r,by rw [zero_add]⟩
    obtain ⟨e,b,q,rfl⟩ := r
    obtain ⟨c,d,p,g,rfl⟩ := ih q h
    exact ⟨_,d,(singleArc e).append p,g,(assoc _ _ _).symm⟩

omit [Scale A] [LE A] in
theorem subset (r : route (Sharp.inside G U) w t s l a) (ne : l ≠ []) : s::l ⊆ U := by
  induction l generalizing a s with
  | nil => contradiction
  | cons y l ih =>
    obtain ⟨e,b,q,_⟩ := r
    intro z h
    rcases List.mem_cons.mp h with rfl|m
    · exact e.2.1
    by_cases eq : l = []
    · subst l
      have : z = y := by simpa using m
      exact this ▸ e.2.2
    exact ih q eq m

theorem catchPath (pos : Positive G w) (un : Unique G w)
    (h : 0 < L) {B : Fin n → Edges n}
    (base : ∀ z, Base (Sharp.inside G U) w z (B z))
    (p : Pick (Sharp.inside G U) w s t l) (long : L ≤ (s::l).length) :
    Happens U L (fun W => ContainsOn (keep (Sharp.inside G U) (W.flatMap B)) s l) := by
  by_cases ne : l = []
  · subst l;apply certain h; rintro _ _ _ ⟨i,j,eq⟩
    have := congrArg List.length eq
    simp at this;omega
  have sub : Sub (Sharp.inside G U) G := fun _ _ e => e.1
  have nd := nodup (fun _ _ e => pos (sub e)) p
  obtain ⟨a,r,best⟩ := p
  apply half h U (s::l) nd (subset r ne) long
  intro z hz W hw
  have via := hubWalk (base z) best (through r hz)
  obtain ⟨k,q⟩ := walk_to_list via
  have eq := un sub best r (changeGraph (fun _ _ e => e.1) q)
  subst k
  intro i j edge
  have e := arcIn q edge
  exact ⟨e.1,List.mem_flatMap.mpr ⟨z,hw,e.2⟩⟩

def Active (G : Rel n) (w : Cost n A) (L : Nat) (i j : Fin n) :=
  ∃ s t l, Pick G w s t l ∧ L ≤ (s::l).length ∧ Arc s l i j

/-- The actual union for the consistent selection. The sample bound concerns
each fixed path. The union bound follows by averaging the edge indicators. -/
theorem selected (pos : Positive G w) (un : Unique G w) (U : Hit.V n) (h : 0 < L) :
    let J := Sharp.inside G U
    ∃ (D : Edges n) (B : Fin n → Edges n), D.Nodup ∧ D.length*L ≤ 4*U.length*U.length ∧
      (∀ i j, (i,j) ∈ D ↔ Active J w L i j) ∧
      (∀ z, (B z).length ≤ 2*U.length ∧ Base J w z (B z)) ∧
      ∀ s t l, Pick J w s t l → L ≤ (s::l).length →
        Happens U L (fun W => ContainsOn (keep J (W.flatMap B)) s l) := by
  classical
  intro J
  let D := (cross (List.finRange n) (List.finRange n)).filter
    (fun e => decide (Active J w L e.1 e.2))
  have nd : D.Nodup := (Slope.pairs (List.nodup_finRange _) (List.nodup_finRange _)).sublist
    List.filter_sublist
  have mem : ∀ i j, (i,j) ∈ D ↔ Active J w L i j := by simp [D,cross_mem]
  let B := fun z => Classical.choose (Path.trees pos z U)
  have spec : ∀ z, (B z).length ≤ 2*U.length ∧ Base J w z (B z) :=
    fun z => Classical.choose_spec (Path.trees pos z U)
  have caught := fun {s t l} => catchPath (s:=s) (t:=t) (l:=l) pos un h (fun z => (spec z).2)
  refine ⟨D,B,nd,?_,mem,spec,fun _ _ _ => caught⟩
  apply bill h D nd B (fun z _ => (spec z).1)
  rintro ⟨i,j⟩ e
  obtain ⟨s,t,l,p,long,k⟩ := (mem i j).mp e
  exact change (caught p long) (fun _ f => (f i j k).2)
end SubsetFT.Draw
