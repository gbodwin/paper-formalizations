import SubsetFT.Cohort
namespace SubsetFT.Directed
variable {n K : Nat} {s x v t : Fin n} {p : Fin n → Fin n} {L : Edges n}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {w : Cost n A}
variable {G R : Rel n} {S : Hit.V n}
open Std Scale

def Initial (G : Rel n) (w : Cost n A) (s : Fin n) (S : Hit.V n)
    (p : Fin n → Fin n) (L : Edges n) :=
  Out G (tree G p) w s ∧ (∀ x y, tree G p x y → (x,y) ∈ L) ∧
    ∀ t, t ∈ S → ∃ R, InTree G R w t ∧ ∀ x y, R x y → (x,y) ∈ L

theorem initial (pos : Positive G w) (s : Fin n) (S : Hit.V n) :
    ∃ p L, L.length ≤ n + S.length * (2*n) ∧ Initial G w s S p L := by
  obtain ⟨p,out⟩ := makeTree pos s
  obtain ⟨M,l,h⟩ := bundle S (Base G w) (2*n) (bothTrees pos)
  refine ⟨p,((List.finRange n).map fun y => (p y,y)) ++ M,by simp;omega,out,?_,?_⟩
  · rintro x y ⟨_,rfl⟩
    exact List.mem_append_left _ (List.mem_map.mpr ⟨y,List.mem_finRange _,rfl⟩)
  intro t ht
  obtain ⟨_,sub,_,R,back,cr⟩ := h t ht
  exact ⟨R,back,fun _ _ e => List.mem_append_right _ (sub (cr _ _ e))⟩

theorem serve (dV : Bool) (pos : Positive G w) (start : Initial G w s S p L)
    (ht : t ∈ S) (P : Fin n → Prop)
    (ok : Below G w s p x t → P x ∧
      ∀ v, Below G w s p x v → ¬Below G w s p v t → ¬P v) :
    Service (avoid G P) w (job G w s t (fault p dV x) L) := by
  by_cases rel : Relevant G (tree G p) w s t (fault p dV x)
  · obtain ⟨R,back,cr⟩ := start.2.2 t ht
    obtain ⟨px,no⟩ := ok (belongs pos start.1 rel)
    have sub : Sub (avoid G P) (cut G (fault p dV x)) := by
      intro i j e
      refine ⟨e.1,Classical.byContradiction (fun no => ?_)⟩
      rcases atHead p dV x i j no with rfl|rfl
      · exact e.2.1 px
      · exact e.2.2 px
    refine detour pos start.1 back start.2.1 cr rel sub ?_
    have safe : ∀ y, Hard G (tree G p) R w s t (fault p dV x) y → ¬P y := by
      intro y hy
      obtain ⟨l,r⟩ := location pos start.1 back hy
      exact no y l r
    exact fun _ _ e i j => ⟨e,safe _ i,safe _ j⟩
  exact trivialJob pos (fun _ _ e => e.1) start.1 start.2.1 rel

def Tasks (p : Fin n → Fin n) (dV : Bool) (G : Rel n) (w : Cost n A) (s : Fin n) (L : Edges n)
    (i : Fin n × Fin n) := job G w s i.2 (fault p dV i.1) L
def Serves (p : Fin n → Fin n) (dV : Bool) (G : Rel n) (w : Cost n A) (s : Fin n) (L : Edges n) (E : Edges n)
    {C : Type} (colors : List C) (J : C → Rel n) :=
  (∀ c, Positive (J c) w) ∧
    ∀ i, i ∈ E → ∃ c, c ∈ colors ∧ Service (J c) w (Tasks p dV G w s L i)

theorem partition (dV : Bool) (pos : Positive G w) (start : Initial G w s S p L) (nd : S.Nodup)
    (pk : 0 < K) (lim : S.length < K*K) :
    ∃ (E M : Edges n) (J : Nat → Rel n) (U : Fin n → Rel n),
      E.length ≤ n*S.length ∧ M.length ≤ n*K ∧
      (∀ x t, t ∈ S → (x,t) ∈ E ∨ (x,t) ∈ M) ∧
      Serves p dV G w s L E (List.range K) J ∧ Serves p dV G w s L M S U := by
  classical
  let B := Below G w s p
  have ex := exceptions B S nd (fun a b => Below.trans a b)
    (fun a b => Below.compare a b) pk
  let X := fun x => Classical.choose (ex x)
  let col := band B S K
  let E := (cross (List.finRange n) S).filter fun i => !(X i.1).contains i.2
  let M := ((List.finRange n).flatMap fun x => (X x).map fun y => (x,y)).filter
    fun i => S.contains i.2
  refine ⟨E,M,fun i => avoid G (fun y => col y = i),fun u => avoid G (fun y => B y u),
    ?_,?_,?_,⟨fun _ _ _ e => pos e.1,?_⟩,fun _ _ _ e => pos e.1,?_⟩
  · apply Nat.le_trans (List.length_filter_le _ _)
    rw [cross_len,List.length_finRange]
    exact Nat.le_refl _
  · apply Nat.le_trans (List.length_filter_le _ _)
    rw [List.length_flatMap]
    have h := sumBound (List.finRange n) (fun x => (X x).length) K
      (fun x _ => (Classical.choose_spec (ex x)).1)
    simpa using h
  · intro x t ht
    by_cases mem : t ∈ X x
    · exact .inr (List.mem_filter.mpr ⟨List.mem_flatMap.mpr
        ⟨x,List.mem_finRange _,List.mem_map.mpr ⟨t,mem,rfl⟩⟩,List.contains_iff_mem.mpr ht⟩)
    · exact .inl (List.mem_filter.mpr ⟨cross_mem.mpr ⟨List.mem_finRange _,ht⟩,by simp [mem]⟩)
  · rintro ⟨x,t⟩ hi
    obtain ⟨m,h⟩ := List.mem_filter.mp hi
    have ht := (cross_mem.mp m).2
    have no : t ∉ X x := by simpa using h
    refine ⟨col x,List.mem_range.mpr (bandSmall B S pk lim x),serve dV pos start ht _ ?_⟩
    intro b
    exact ⟨rfl,fun v xv vt eq => vt ((Classical.choose_spec (ex x)).2 t ht b no v xv eq)⟩
  · rintro ⟨x,t⟩ hi
    have ht : t ∈ S := List.contains_iff_mem.mp (List.mem_filter.mp hi).2
    exact ⟨t,ht,serve dV pos start ht _ (fun b => ⟨b,fun _ _ h => h⟩)⟩

theorem finish (dV : Bool) (pos : Positive G w) (start : Initial G w s S p L)
    {D : Edges n} (base : L ⊆ D)
    (works : ∀ x t, t ∈ S → Supports G w s t (fault p dV x) D) :
    Preserves G (keep G D) w (rootPairs s S) (single true dV) := by
  apply preserves_of_route (fun _ _ e => e.1)
  rintro f hf u t ⟨rfl,ht⟩ b h
  by_cases r : Relevant G (tree G p) w u t f
  · obtain ⟨a,v,⟨_,pv⟩,no⟩ := lost pos start.1 r
    cases f with
    | ok => exact False.elim (no trivial)
    | vertex x =>
      have eq : dV = true := hf
      subst dV
      exact works x t ht b h
    | edge x y =>
      have eq : dV = false := hf.1
      subst dV
      simp [live] at no
      have same : p y = x := by rw [← no.2,pv,no.1]
      subst x
      exact works y t ht b h
    | pair => simp [single] at hf
  obtain ⟨_,q,l⟩ := h
  have easy : Via G (tree G p) w u t f := Classical.byContradiction
    (fun k => r ⟨⟨_,q⟩,k⟩)
  obtain ⟨_,z,k⟩ := easy.route q start.1.1 (L := D) (fun _ _ e => base (start.2.1 _ _ e))
  exact ⟨_,z,le_trans k l⟩
end SubsetFT.Directed
