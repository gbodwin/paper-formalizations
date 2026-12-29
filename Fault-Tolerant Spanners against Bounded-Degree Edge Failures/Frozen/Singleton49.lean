prelude
import Example49
namespace Select49
open JointCover Moving Coordinate Fabric
variable {V : Type} [DecidableEq V] {G : List (V × V)} {W h s B H : Nat}
def mark (x z : V) := decide (z=x)
def wall (x : V) (H : Nat) (e : V × V) :=
  if mark x e.1=mark x e.2 then 0 else H

theorem barrier (x : V) : Cut (Adj G) H (wall x H) := by
  refine ⟨by intro u v;simp [wall,eq_comm],by intro u;simp [wall],?_⟩
  intro u v _;unfold wall;split <;> omega

theorem isolated {x y : V} (ne : x≠y) :
    sep (Adj G) (wall x H) H (x,y)=1 := by
  unfold sep
  split
  next ok =>
    obtain ⟨l,t,_,d⟩ := ok
    obtain ⟨e,u,z⟩ := crosses_trail (side:=mark x) t (by simp [mark,Ne.symm ne])
    have k := summand u (wall x H)
    rw [show wall x H e=H by exact ite_eq_right z] at k
    have := List.length_pos_of_mem u
    omega
  next => rfl

def inventory (G : List (V × V)) (x : V) (Z : List V) :=
  (G.filter fun e => decide (mark x e.1=mark x e.2)) ++ Z.map (Prod.mk x)

theorem enough {x : V} {Z : List V} (ok : ∀ z, Adj G x z → z ∈ Z) :
    Covers (Adj G) (inventory G x Z) := by
  intro u v e
  by_cases a : u=x
  · subst u;exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨v,ok v e,rfl⟩))
  by_cases b : v=x
  · subst v;exact .inr (List.mem_append_right _ (List.mem_map.mpr ⟨u,ok u (Or.symm e),rfl⟩))
  rcases e with e|e
  · exact .inl (List.mem_append_left _ (List.mem_filter.mpr ⟨e,by simp [mark,a,b]⟩))
  · exact .inr (List.mem_append_left _ (List.mem_filter.mpr ⟨e,by simp [mark,a,b]⟩))

theorem wallCost (x : V) (Z : List V) :
    mass (inventory G x Z) (wall x H) ≤ Z.length*H := by
  unfold inventory;rw [appMass]
  have e : mass (G.filter fun i => decide (mark x i.1=mark x i.2)) (wall x H) ≤ 0 := by
    apply Nat.le_trans (mono (z:=fun _=>0) ?_) (by simp [mconst])
    intro i hi
    simp [wall,of_decide_eq_true (List.mem_filter.mp hi).2]
  rw [Nat.eq_zero_of_le_zero e,Nat.zero_add,mapMass,← mconst]
  apply mono
  intro z _
  unfold wall;split <;> omega

theorem capacity (ex : Expands G W h s B) (wide : 0<s*h)
    {x y : V} (edge : Adj G x y) (ne : x≠y)
    {Z : List V} (ok : ∀ z, Adj G x z → z ∈ Z) : W ≤ Z.length*B := by
  let D := List.replicate W (x,y)
  have cap : WeightedUnit (fun _ => W) D := by
    intro r v
    rw [PairLaw.rep];unfold loadSide hit;split <;> split <;> simp
  have loc : Local (Adj G) h D := by
    intro e he
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp he
    exact ⟨[(x,y)],.step _,by simpa using (show ValidArc (Adj G) (x,y) from .inr edge),
      by simp;exact Nat.pos_of_mul_pos_left wide⟩
  have p := ex D cap loc _ (enough ok) _ (barrier x)
  rw [PairLaw.rep,isolated ne,Nat.mul_one,Nat.mul_one] at p
  apply Nat.le_of_mul_le_mul_right _ wide
  rw [Nat.mul_right_comm Z.length]
  exact Nat.le_trans p (Nat.mul_le_mul_right _ (wallCost x Z))
end Select49
