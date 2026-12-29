import VFTEmulators.Admission

namespace VFTEmulators
open Finset
noncomputable section

theorem label_family {T : Type*} [DecidableEq T] (A : Finset T) {m : ℕ}
    (hm : 0 < m) (bound : A.card ≤ m) : ∃ f : T → Fin m, Set.InjOn f ↑A := by
  obtain ⟨pack⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥A ≤ Fintype.card (Fin m) by simpa using bound)
  let f := fun a : T => if h : a ∈ A then pack ⟨a,h⟩ else ⟨0,hm⟩
  refine ⟨f,?_⟩
  intro x hx y hy eq
  have same : pack ⟨x,hx⟩ = pack ⟨y,hy⟩ := by
    change x ∈ A at hx
    change y ∈ A at hy
    simpa only [f,dite_eq_left hx,dite_eq_left hy] using eq
  exact congrArg Subtype.val (pack.injective same)

variable {V B : Type*} [DecidableEq B] [DecidableEq V] [Fintype B]
  {J : Graph B} {π : B → V} {ρ : Sym2 B → ℕ}
  {F : Sym2 B → Finset V} {pref : Sym2 B → Ledger V} {k τ d : ℕ}
local notation "rule" => gate J π ρ pref k d τ

theorem gate_quota [Nonempty V] (hw : Set.InjOn ρ ↑J) (unique : Set.InjOn (projectEdge π) ↑J)
    (money : Funded J π ρ pref k d) (hd : 0 < d) (large : 4*k ≤ τ) (ht : 0 < τ) :
    WithinQuota J π ρ F k τ rule := by
  classical
  let A := family J π ρ F k rule k
  have pack : ∀ uv, ∃ f : List (Sym2 B) → Fin (τ^(k/2)), Set.InjOn f ↑(A uv) :=
    fun uv => label_family (A uv) (pow_pos ht _) (per_pair hw unique money hd large k uv)
  choose code inj using pack
  have choosePair : ∀ p, SALAD J π ρ F k rule p → ∃ uv, p ∈ A uv := by
    intro p ok
    obtain ⟨e,x,t⟩ := ok.1.1
    obtain ⟨y,u⟩ := from_alternating t
    exact ⟨(π x,π y),family_mem.mpr ⟨(alternating_info t).1,⟨p,ok.1,.root⟩,ok.2,x,y,u,rfl⟩⟩
  choose! pair mem using choosePair
  refine ⟨fun p => ((pair p).1,(pair p).2,code (pair p) p),?_⟩
  intro p hp q hq eq
  obtain ⟨l,z⟩ := Prod.mk.inj eq
  obtain ⟨r,same⟩ := Prod.mk.inj z
  have pp : pair p = pair q := Prod.ext l r
  have mp := mem p hp
  rw [pp] at mp same
  exact inj _ mp (mem q hq) same

end
end VFTEmulators
