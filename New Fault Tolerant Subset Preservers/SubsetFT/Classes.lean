import SubsetFT.Sharing
namespace SubsetFT.Multi
open Sharp Rect Directed
variable {n K L : Nat} {G : Rel n} {s : Fin n} {S : Hit.V n}
    {p : Fin n → Fin n} {B : Edges n}

def rows (X : Fin n → Hit.V n) : Edges n :=
  (List.finRange n).flatMap fun x => (X x).map fun t => (x,t)

theorem rowMem {X : Fin n → Hit.V n} {x t : Fin n} :
    (x,t) ∈ rows X ↔ t ∈ X x := by simp [rows]

def Account (f : Frame n) (R k : Nat) (E : Edges n) :=
  E.length ≤ n*k ∧ (E.map (fee f R)).sum ≤ k*(n*(height n*(2*(3*R)+1)))

theorem account (f : Frame n) (R k : Nat) (X : Fin n → Hit.V n)
    (hx : ∀ x, (X x).length ≤ k) : Account f R k (rows X) := by
  constructor
  · rw [rows,List.length_flatMap]
    simpa using sumBound (List.finRange n) (fun x => ((X x).map fun t => (x,t)).length)
      k (fun i _ => by simpa using hx i)
  apply Nat.le_trans _ (Nat.mul_le_mul_left k (f.budget R))
  unfold rows
  generalize List.finRange n = W
  induction W with
  | nil => simp
  | cons i W ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,Nat.mul_add]
    apply Nat.add_le_add _ ih
    apply Nat.le_trans (sumBound _ _ (f.bill R i).length (by
      intro j hj
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp hj
      exact Nat.le_refl _))
    rw [List.length_map]
    exact Nat.mul_le_mul_right _ (hx i)

def Jobs (f : Frame n) (L : Nat) (dV : Bool) (B E : Edges n) {C : Type}
    (colors : List C) (J : C → Rel n) :=
  ∀ i, i ∈ E → ∃ c, c ∈ colors ∧ Local (J c) (unit n) (f.patch L i.1)
    (Tasks f.p dV f.G (unit n) f.s B i)

theorem classes (dV : Bool) (start : Initial G (unit n) s S p B) (nd : S.Nodup)
    (far : ∀ t, t ∈ S → Far (corridor G s t p) L B)
    (pk : 0 < K) (lim : S.length < K*K) :
    let f := Frame.mk G s p
    ∃ (E M : Edges n) (J : Nat → Rel n) (U : Fin n → Rel n),
      Account f (L+2) S.length E ∧ Account f (L+2) K M ∧
      (∀ x t, t ∈ S → (x,t) ∈ E ∨ (x,t) ∈ M) ∧
      Jobs f (L+2) dV B E (List.range K) J ∧ Jobs f (L+2) dV B M S U := by
  classical
  intro f
  let A := Below G (unit n) s p
  have ex := exceptions A S nd (fun a b => Below.trans a b)
    (fun a b => Below.compare a b) pk
  let X := fun x => Classical.choose (ex x)
  let col := band A S K
  let ordinary := fun x => S.filter fun t => !(X x).contains t
  let special := fun x => (X x).filter fun t => S.contains t
  refine ⟨rows ordinary,rows special,fun i => avoid G (fun y => col y = i),
    fun u => avoid G (fun y => A y u),account _ _ _ _ (fun _ => List.length_filter_le _ _),
    account _ _ _ _ (fun x => Nat.le_trans (List.length_filter_le _ _)
      (Classical.choose_spec (ex x)).1),?_,?_,?_⟩
  · intro x t ht
    by_cases mem : t ∈ X x
    · exact .inr (rowMem.mpr (List.mem_filter.mpr ⟨mem,List.contains_iff_mem.mpr ht⟩))
    · exact .inl (rowMem.mpr (List.mem_filter.mpr ⟨ht,by simp [mem]⟩))
  · rintro ⟨x,t⟩ hi
    obtain ⟨ht,h⟩ := List.mem_filter.mp (rowMem.mp hi)
    have no : t ∉ X x := by simpa using h
    refine ⟨col x,List.mem_range.mpr (bandSmall A S pk lim x),assign dV start ht (far t ht) _ ?_⟩
    intro b
    exact ⟨rfl,fun v xv vt eq => vt ((Classical.choose_spec (ex x)).2 t ht b no v xv eq)⟩
  · rintro ⟨x,t⟩ hi
    have ht : t ∈ S := List.contains_iff_mem.mp (List.mem_filter.mp (rowMem.mp hi)).2
    exact ⟨t,ht,assign dV start ht (far t ht) _ (fun b => ⟨b,fun _ _ h => h⟩)⟩
end SubsetFT.Multi
