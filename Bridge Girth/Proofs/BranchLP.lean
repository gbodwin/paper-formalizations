import LPEnds
set_option autoImplicit false
namespace Bridge.Clean.LP
open Std Lean.Grind
open OrderedRing
open scoped Classical
variable {R X : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
    {a b B : R} {xs : List X} {x : X}
attribute [local instance] Semiring.natCast Ring.intCast
variable {u : Env X R} {f g : Form X R} {fs : List (Form X R)}

def Optimal (P : Env X R → Prop) (xs : List X) (f : Form X R) :=
  (∃ u, P u) → ∃ u, P u ∧ (∀ y∈xs, Q (u y)) ∧ ∀ v, P v → f v≤f u

omit [LT R] [LawfulOrderLT R] [OrderedRing R] in
theorem finite {Y : Type} {L : List Y} {P : Y → Env X R → Prop}
    (sub : ∀ y∈L, Optimal (P y) xs f) : Optimal (fun u => ∃ y∈L, P y u) xs f := by
  induction L with
  | nil => rintro ⟨u,y,h,_⟩;cases h
  | cons a L ih =>
    intro h
    have e := sub _ (.head _)
    have k := ih (fun _ i => sub _ (.tail _ i))
    let left := P a
    let right := fun u => ∃ y∈L, P y u
    have eq : ∀ u, (∃ y∈a::L, P y u) ↔ left u ∨ right u := by simp [left,right]
    simp only [eq] at h ⊢
    by_cases l : ∃ u, left u
    · obtain ⟨v,p,r,t⟩ := e l
      have tv : ∀ w, left w → f w≤f v := t
      by_cases b : ∃ u, right u
      · obtain ⟨w,g,q,z⟩ := k b
        have zw : ∀ u, right u → f u≤f w := z
        by_cases a : f v≤f w
        · exact ⟨w,.inr g,q,fun u i => i.elim (fun c => Std.IsPreorder.le_trans _ _ _ (tv u c) a) (zw u)⟩
        exact ⟨v,.inl p,r,fun u i => i.elim (tv u) (fun c => Std.IsPreorder.le_trans _ _ _ (zw u c) (by exact (Std.IsLinearOrder.le_total _ _).resolve_left a))⟩
      exact ⟨v,.inl p,r,fun u i => tv u (i.resolve_right (fun g => b ⟨_,g⟩))⟩
    obtain ⟨v,p⟩ := h
    obtain ⟨u,w,q,z⟩ := k ⟨v,p.resolve_left (fun g => l ⟨_,g⟩)⟩
    exact ⟨u,.inr w,q,fun v i => z _ (i.resolve_left (fun g => l ⟨_,g⟩))⟩

noncomputable def expand (x : X) (g : Form X R) (u : Env X R) := put x u (g u)

noncomputable def reduce (x : X) (g : Form X R) (B : R) (fs : List (Form X R)) :=
  g::(fun u => B + g u * (-1))::fs.map (fun f => f ∘ expand x g)

theorem down (nd : x∉xs) : Valid xs B (reduce x g B fs) u ↔ Valid (x::xs) B fs (expand x g u) := by
  have e : ∀ y∈xs, expand x g u y=u y := by
    intro y i
    have n : y≠x := fun h => nd (h ▸ i)
    simp [expand,put,n]
  have a : expand x g u x=g u := by simp [expand,put]
  simp only [Valid,reduce,List.forall_mem_cons,List.forall_mem_map,Function.comp_apply,a]
  have b : (0 : R) ≤ B + g u * (-1) ↔ g u≤B := by clear e a;grind
  rw [b]
  constructor
  · rintro ⟨z,i,j,k⟩
    exact ⟨⟨⟨i,j⟩,fun y m => by rw [e y m];exact z y m⟩,k⟩
  rintro ⟨⟨⟨i,j⟩,z⟩,k⟩
  exact ⟨fun y m => by rw [← e y m];exact z y m,i,j,k⟩
end Bridge.Clean.LP
