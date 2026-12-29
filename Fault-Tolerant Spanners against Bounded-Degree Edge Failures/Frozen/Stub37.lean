prelude
import Usage37
namespace Twin
open JointCover Host Fabric
variable {V A E : Type} [DecidableEq A] [DecidableEq E]
  {xs : List A} {G : List E} {g : A → V × V} {phys : E → V × V}

def keys (xs : List A) := xs.flatMap (fun a => [(a,false),(a,true)])
def arcs (xs : List A) (G : List E) : List (Label A E) :=
  (keys xs).map Sum.inl ++ (keys G).map Sum.inr
def cap (D : A → Nat) (c : Nat) : Label A E → Nat
  | .inl k => D k.1
  | .inr _ => c

def raw (xs : List A) (P : Twin.Plan A E) (u : Label A E) :=
  paired xs (fun k => mass (P k) (fun z => z.1 * mass (column k z.2) (hit u)))

def Legal (g : A → V × V) (phys : E → V × V) (xs : List A) (G : List E) (L : Nat)
    (P : Twin.Plan A E) := ∀ k : Key A, k.1 ∈ xs → ∀ z ∈ P k,
      Walk phys G (endpoint g k).1 (endpoint g k).2 z.2 ∧ z.2.length ≤ L

omit [DecidableEq A] in
theorem mem_keys {k : Key A} : k ∈ keys xs ↔ k.1 ∈ xs := by
  rcases k with ⟨a,_|_⟩ <;> simp [keys]

omit [DecidableEq A] [DecidableEq E] in
theorem stub_mem {k : Key A} : Sum.inl k ∈ arcs xs G ↔ k.1 ∈ xs := by
  simp [arcs,mem_keys]

omit [DecidableEq A] [DecidableEq E] in
theorem road_mem {b : Edge E} : Sum.inr b ∈ arcs xs G ↔ b.1 ∈ G := by
  simp [arcs,mem_keys]

theorem road_use (xs : List A) (P : Twin.Plan A E) (b : Edge E) :
    raw xs P (.inr b) = traffic xs P b := by
  have eq (k : Key A) (p : Word E) :
      mass (column k p) (hit (Sum.inr b)) = mass p (hit b) := by
    rw [column,mcons,mapMass]
    simp [hit];rfl
  simp only [raw,eq,traffic]

theorem stub_use {k : Key A} (nd : xs.Nodup) (hk : k.1 ∈ xs) (P : Twin.Plan A E) :
    raw xs P (.inl k) = mass (P k) Prod.fst := by
  let val := fun t => mass (P t) Prod.fst
  let w := fun a => val (a,false)*hit k (a,false) + val (a,true)*hit k (a,true)
  have col (t : Key A) (p : Word E) :
      mass (column t p) (hit (Sum.inl k)) = hit k t := by
    rw [column,mcons,mapMass]
    simp [hit,mconst]
  have eq : raw xs P (.inl k) = mass xs w := by
    simp only [raw,paired,col,mscale,w,val]
  have self : w k.1 = val k := by
    rcases k with ⟨a,_|_⟩ <;> simp [w,hit]
  have other (a : A) (ha : k.1 ≠ a) : w a = 0 := by
    rcases k with ⟨b,_|_⟩ <;> simp [w,hit,Ne.symm ha]
  rw [eq]
  apply Nat.le_antisymm
  · refine one_owner nd (j := k.1) ?_ (fun a _ ha => other a ha)
    intro a _
    by_cases h : k.1 = a
    · subst a;exact Nat.le_of_eq self
    · rw [other a h];exact Nat.zero_le _
  · exact Nat.le_trans (Nat.le_of_eq self.symm) (summand hk w)

omit [DecidableEq A] [DecidableEq E] in
theorem exactColumns {L : Nat} {P : Twin.Plan A E} :
    Legal g phys xs G L P ↔
    ∀ k : Key A, k.1 ∈ xs → ∀ z ∈ P k,
      Travel g phys G (.inl k) (.inr (endpoint g k).2) (column k z.2) ∧
      (column k z.2).length ≤ L+1 := by
  constructor
  · exact fun h k hk z hz => forced.mpr ⟨_,rfl,h k hk z hz⟩
  · intro h k hk z hz
    obtain ⟨p,hp,hr⟩ := forced.mp (h k hk z hz)
    have hi : z.2 = p := by
      have inj (u v : Word E) (eq : u.map (Sum.inr (α := Key A)) = v.map Sum.inr) : u = v := by
        induction u generalizing v with
        | nil => simpa using eq.symm
        | cons a u ih =>
          cases v with
          | nil => contradiction
          | cons b v =>
            simp at eq
            rw [eq.1,ih _ eq.2]
      exact inj _ _ (List.cons.inj hp).2
    rw [hi]
    exact hr
end Twin
