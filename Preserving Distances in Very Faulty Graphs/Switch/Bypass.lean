import Switch.Shell
namespace VeryFaulty.Unit.Switch.Bypass
open Sum Corridor
variable {V A B D : Type} {l g t : ℕ} (X : A → V) (Y : B → V)
abbrev N (V A B : Type) (t : ℕ) := Node (V ⊕ Bool) (A ⊕ B) t
abbrev i (x : V) : N V A B t := inl (inl x)

def links (G : Edges V) : Links (V ⊕ Bool) (A ⊕ B) where
  src := Sum.elim (fun a => inl (X a)) (fun _ => inr true)
  dst := Sum.elim (fun _ => inr false) (fun b => inl (Y b))
  turn
    | inl x,inl y => (x,y) ∈ G
    | inr x,inr y => x = false ∧ y = true
    | _,_ => False
  useD _ := True

variable [Fintype V] [Fintype A] [Fintype B]
noncomputable abbrev graph (G : Edges V) (t : ℕ) := Corridor.graph (links X Y G) t
theorem fixed {K : (D → Bool) → Edges V} (f : Fixed K) :
    Fixed (fun z => graph X Y (K z) t) := by
  rintro ((_ | _) | ⟨_,_⟩) ((_ | _) | ⟨_,_⟩) <;>
    simp only [graph,Corridor.mem,Arc,links] <;> first | exact f _ _ | exact .inl fun _ => trivial

theorem clean {G : Edges V} (c : Clean G) : Clean (graph X Y G t) := by
  apply Corridor.clean
  · rintro (_|_) (_|_) <;> simp only [links]
    · exact fun a => c a
    · simp
    · simp
    · rintro ⟨rfl,rfl⟩; simp
  · rintro (_|_) _ <;> simp [links]

theorem path (G : Edges V) (ht : 0 < t) (a : A) (b : B) :
    Walk (graph X Y G t) one (i (X a)) (i (Y b)) (t+1+1+(t+1)) := by
  let Z := links X Y G
  have e : (inl (inr false),inl (inr true)) ∈ graph X Y G t :=
    (mem Z).mpr ⟨rfl,rfl⟩
  exact ((along Z ht (inl a) trivial).forward e).append (along Z ht (inr b) trivial)

theorem far {G : Edges V} (sep : Separated G X Y l) (a : A) (b : B)
    (gl : g ≤ l) (fit : l+g ≤ t+1+1+(t+1)) (hl : t+1+1 ≤ l)
    (f : Far G (X a) (Y b) (l+g)) :
    Far (graph X Y G t) (i (X a)) (i (Y b)) (l+g) := by
  obtain ⟨p,hp,x,y,lo,hi,cap⟩ := core_potential sep a b f
  let z : V ⊕ Bool → ℕ := Sum.elim p (fun k => if k then t+1+1 else t+1)
  have h : Feasible (graph X Y G t) one (interpolate (links X Y G) z) := by
    apply Corridor.extend
    · rintro (u|u) (v|v) he <;> simp only [links] at he
      · exact hp he
      · obtain ⟨rfl,rfl⟩ := he; simp [z]
    · rintro (u|v) _ <;> simp only [links,z,Sum.elim_inl,Sum.elim_inr] <;> simp
      · have := lo u; omega
      · have := hi v; have := cap (Y v); omega
  intro d w
  simpa [i,interpolate,z,x,y] using potential h w

variable {X Y} {x : D → A} {y : D → B} {K : (D → Bool) → Edges V}
theorem code (c : Code K X Y x y l g) (fit : l+g = t+1+1+(t+1)) (hl : t+1+1 ≤ l) :
    Code (fun z => graph X Y (K z) t) (fun a => i (X a)) (fun b => i (Y b)) x y l g := by
  refine ⟨fun z => clean X Y (c.clean z),?_,?_,?_⟩
  · intro z a b
    exact far X Y (g := 0) (c.sep z) a b (by omega) (by omega) hl (c.sep z a b)
  · intro z r b
    exact walk_map (c.yes z r b) i (fun _ _ e => (mem (links X Y (K z))).mpr e)
  · intro z r b
    exact far X Y (c.sep z) _ _ (by omega) fit.le hl (c.no z r b)
end VeryFaulty.Unit.Switch.Bypass
