import Obstacle.Certificate

namespace Obstacle
open AdditiveLB AdditiveLB.Base AdditiveLB.Exact

/-- A mixed-radix number with a checked range and no collisions. -/
structure Rank (α : Type) (n : ℕ) where
  code : α → Fin n
  inj : Function.Injective code

namespace Rank
variable {α β : Type} {m n : ℕ}

def val (r : Rank α n) (x : α) := (r.code x).val

theorem unique (r : Rank α n) : Function.Injective r.val :=
  fun _ _ h ↦ r.inj (Fin.ext h)

theorem onto (r : Rank α n) [Fintype α] (t : Table α) (h : t.rows.length = n) :
    Function.Surjective r.code := by
  apply ((Fintype.bijective_iff_injective_and_card r.code).mpr ⟨r.inj,?_⟩).2
  rw [← t.size,h,Fintype.card_fin]

def fin (n : ℕ) : Rank (Fin n) n := ⟨id,Function.injective_id⟩
def bit : Rank Bool 2 :=
  ⟨fun b ↦ if b then 1 else 0,by intro a b; cases a <;> cases b <;> simp⟩

def pair (r : Rank α m) (s : Rank β n) : Rank (α × β) (m*n) where
  code z := ⟨n*r.val z.1 + s.val z.2,by
    calc
      _ < n*r.val z.1 + n := Nat.add_lt_add_left (s.code z.2).isLt _
      _ = (r.val z.1+1)*n := by rw [Nat.add_mul,one_mul,Nat.mul_comm n]
      _ ≤ _ := Nat.mul_le_mul_right _ (r.code z.1).isLt⟩
  inj := by
    intro x y eq
    have h : n*r.val x.1 + s.val x.2 = n*r.val y.1 + s.val y.2 := congrArg Fin.val eq
    have h₁ := (s.code x.2).isLt
    have h₂ := (s.code y.2).isLt
    have hn := Nat.zero_lt_of_lt h₁
    apply Prod.ext
    · apply r.unique
      simpa only [Nat.mul_add_div hn,val,Nat.div_eq_of_lt h₁,Nat.div_eq_of_lt h₂,
        Nat.add_zero] using congrArg (fun z ↦ z/n) h
    · apply s.unique
      simpa only [Nat.mul_add_mod,val,Nat.mod_eq_of_lt h₁,Nat.mod_eq_of_lt h₂]
        using congrArg (fun z ↦ z%n) h

def grid (n : ℕ) : (d : ℕ) → Rank (Fin d → Fin n) (n^d)
  | 0 => ⟨fun _ ↦ ⟨0,by simp⟩,fun _ _ _ ↦ Subsingleton.elim _ _⟩
  | d+1 =>
    let r := (fin n).pair (grid n d)
    ⟨fun x ↦ Fin.cast Nat.pow_succ'.symm (r.code (x 0,Fin.tail x)),by
      intro x y eq
      have h := r.inj (a₁ := (x 0,Fin.tail x)) (a₂ := (y 0,Fin.tail y))
        (Fin.ext (congrArg (@Fin.val (n^(d+1))) eq))
      simpa only [Fin.cons_self_tail] using congrArg
        (fun z : Fin n × (Fin d → Fin n) ↦ Fin.cons (α := fun _ ↦ Fin n) z.1 z.2) h⟩
end Rank

variable (d k m : ℕ)
def pointID : Rank (V d k m) (vCount d k m) :=
  (Rank.grid (2*(k*m)) d).pair (Rank.fin ((d+2)*k*m^2))
def baseID : Rank (P d k m) (pCount d k m) :=
  (Rank.grid m d).pair ((Rank.grid (k*m) d).pair (Rank.fin (m^2)))
def labelID := (baseID d k m).pair (baseID d k m)
def chainID : Rank (Chains d k m) (aCount d k m) :=
  Rank.bit.pair ((baseID d k m).pair ((Rank.fin k).pair (pointID d k m)))
def cliqueID := Rank.bit.pair ((pointID d k m).pair (pointID d k m))
def nodeID : Rank (Nodes d k m) (nCount d k m) :=
  (chainID d k m).pair (Rank.fin (radius k+1))

theorem full_ids :
    Function.Bijective (labelID d k m).code ∧ Function.Bijective (chainID d k m).code ∧
    Function.Bijective (nodeID d k m).code := by
  obtain ⟨_,_,q,a,n⟩ := counts d k m
  rw [pow_two] at q
  exact ⟨⟨(labelID d k m).inj,(labelID d k m).onto (demands d k m) q⟩,
    ⟨(chainID d k m).inj,(chainID d k m).onto (arcs d k m) a⟩,
    ⟨(nodeID d k m).inj,(nodeID d k m).onto (vertices d k m) n⟩⟩

def byNumber (ids : List ℕ) (r : Labels d k m) := ids.contains ((labelID d k m).val r)

theorem byNumber_iff (ids : List ℕ) (r : Labels d k m) :
    r ∈ maskSet (byNumber d k m ids) ↔ (labelID d k m).val r ∈ ids := by
  simp [maskSet,byNumber]

end Obstacle
