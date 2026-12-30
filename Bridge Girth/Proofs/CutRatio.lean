import LayerRobust
set_option autoImplicit false
namespace Bridge.Clean.Offline
open Hop Hop.Core Distance Distance.Online
open scoped Classical
variable {P V Q W : Type} {E : Edge P V} {F : Edge Q W} {A : P → P → Prop}
  {s : Rows P V} {ps : List P} {vs : List V} {n p T k : Nat}

namespace Cut
open Dye
variable {I : Type} {color : P → I} {L : I → Nat → W → Prop} {r : P}
    {m t h B : Nat} {deleted : W → V → Prop}

variable {ws pool : List W} {family : List (List W)} {d l : Nat}

variable {cs : List I} {points : List (I × V)} {loss target price : Nat}

def join (f g : W → V → Prop) := fun w v => f w v ∨ g w v

theorem subadd (ws : List W) (vs : List V) (f g : W → V → Prop) :
    cost ws vs (join f g) ≤ cost ws vs f + cost ws vs g := by
  unfold cost
  rw [← add]
  apply mon
  intro x _
  rw [← flags,← flags,← flags,← add]
  apply mon
  intro y _
  by_cases a : f y x <;> by_cases b : g y x <;> simp [join,flag,a,b]

/-- Only the decrease in the number of surviving demands is charged. -/
theorem iterate (ws : List W) (vs : List V) (live : (W → V → Prop) → Nat)
    {den : Nat} (step : ∀ f, target < live f → ∃ g, live (join f g) < live f ∧
      den * cost ws vs g ≤ price * (live f - live (join f g))) (f : W → V → Prop) :
    ∃ u, live u ≤ target ∧ den * cost ws vs u ≤ den * cost ws vs f + price * live f := by
  suffices ∀ m, ∀ v, live v=m → ∃ u, live u ≤ target ∧
      den * cost ws vs u ≤ den * cost ws vs v + price * live v from this _ f rfl
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro v eq
    by_cases ok : live v ≤ target
    · exact ⟨v,ok,Nat.le_add_right _ _⟩
    obtain ⟨g,h,p⟩ := step v (by omega)
    obtain ⟨u,i,t⟩ := ih _ (Nat.lt_of_lt_of_eq h eq) _ rfl
    have e := Nat.mul_le_mul_left den (subadd ws vs v g)
    rw [Nat.mul_add] at e
    have a := Nat.mul_le_mul_left price (Nat.le_of_lt h)
    rw [Nat.mul_sub] at p
    exact ⟨u,i,by omega⟩

noncomputable def live (s : Rows P V) (E : Edge P V) (color : P → I)
    (L : I → Nat → W → Prop) (t : Nat) (ps : List P) (del : W → V → Prop) :=
  count ps (Connected s E color L t del)

/-- Integer form of the uniform vertex LP certificate in the residual
instance. The cost below is before division by m. -/
def UniformLP (s : Rows P V) (E : Edge P V) (color : P → I) (L : I → Nat → W → Prop)
    (t : Nat) (ps : List P) (del : W → V → Prop) (m : Nat) :=
  ∃ w h : Nat, (w=1 ∧ h=t) ∧ m ≤ live s E color L t ps del * h ∧
    ∀ r∈ps, ∀ n v u, Route s E color L t r n v u →
      (∀ i, i<n → ¬del (u i) (v i)) → h ≤ n*w

theorem fractional (d : Data E s ps vs) (a : Absolute E) (g : DAG E)
    (p : 0<t) (l : Disjoint L) (f : W → V → Prop) :
    UniformLP s E color L t ps f (live s E color L t ps f * t) := by
  refine ⟨1,t,⟨rfl,rfl⟩,Nat.le_refl _,?_⟩
  intro r _ n v u q _
  rw [claim58 d a g p l q,Nat.mul_one]
  exact Nat.le_refl _

/-- If sufficiently many group-vertex pairs are covered, some residual
instance has large sparsity for *every* cut, relative to the uniform LP
value. No assumption on the size of an optimum cut is needed. -/
theorem sparsity (d : Data E s ps vs) (a : Absolute E) (g : DAG E)
    (p : 0<t) (q : Covered s color cs points) (l : Disjoint L)
    (h : Robust cs ws L t loss) (eq : cs.length=ws.length)
    (c : ∀ r∈ps, mass s Prod.fst r ≤ B) (target price : Nat)
    (margin : 16 * (price * ps.length) <
      ((target+1)*t) * (points.length - (vs.length*loss + ps.length*t + B*target))) :
    let k := live s E color L t ps
    ∃ f, target < k f ∧ UniformLP s E color L t ps f (k f*t) ∧
      ∀ z, k (join f z) < k f →
        price * (k f - k (join f z)) < k f*t*cost ws vs z := by
  let k := live s E color L t ps
  let den := (target+1)*t
  apply Classical.byContradiction
  intro no
  have step : ∀ f, target < k f → ∃ z, k (join f z) < k f ∧
      den * cost ws vs z ≤ price * (k f - k (join f z)) := by
    intro f lt
    apply Classical.byContradiction
    intro bad
    apply no
    refine ⟨f,lt,fractional d a g p l f,?_⟩
    intro z r
    apply Nat.lt_of_not_ge
    intro le
    have b : den ≤ k f*t := Nat.mul_le_mul_right _ lt
    exact bad ⟨z,r,Nat.le_trans (Nat.mul_le_mul_right _ b) le⟩
  let empty := fun (_ : W) (_ : V) => False
  obtain ⟨u,i,b⟩ := iterate ws vs k step empty
  have cheap : cost ws vs empty=0 := by
    have v : count ws (fun _ => False)=0 := by
      induction ws with
      | nil => rfl
      | cons x w ih => simp [count,select] at *
    simp only [cost,empty,v,Dye.const,Nat.mul_zero]
  have init : k empty ≤ ps.length := sub.length_le
  have z := cutLower d p q h eq c u target i
  have lo := Nat.mul_le_mul_left den
    (show points.length - (vs.length*loss + ps.length*t + B*target) ≤ 16*cost ws vs u by omega)
  rw [Nat.mul_left_comm den 16] at lo
  rw [cheap,Nat.mul_zero,Nat.zero_add] at b
  exact Nat.not_le_of_lt margin (Nat.le_trans lo
    (Nat.mul_le_mul_left 16 (Nat.le_trans b (Nat.mul_le_mul_left _ init))))
end Cut
end Bridge.Clean.Offline
