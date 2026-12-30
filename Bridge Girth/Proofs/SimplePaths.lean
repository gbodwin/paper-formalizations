import DrawFinal
set_option autoImplicit false
namespace Bridge.Clean.Paths
open Offline Flow
open scoped Classical
variable {V : Type} {G Y : V → V → Prop} {x y z : V}
    {d : V × V} {b n p k N T K : Nat} {l : List (V × V)}

inductive Route (G : V → V → Prop) : V → V → List (V × V) → Prop
| nil (x : V) : Route G x x []
| step {x y z : V} {l : List (V × V)} :
    G x y → Route G y z l → Route G x z ((x,y)::l)

def Simple (l : List (V × V)) (y : V) := (l.map Prod.fst ++ [y]).Nodup

theorem suffix (r : Route G y z l) (s : Simple l z) (m : x∈l.map Prod.fst ++ [z]) :
    ∃ l', Route G x z l' ∧ Simple l' z := by
  induction r with
  | nil =>
    simp at m
    subst x
    exact ⟨[],.nil _,by simp [Simple]⟩
  | @step u a z l e w ih =>
    rcases List.mem_cons.mp m with i|i
    · subst x;exact ⟨_,.step e w,s⟩
    exact ih (List.nodup_cons.mp s).2 i

theorem simple (w : Travel G x y k) : ∃ l, Route G x y l ∧ Simple l y := by
  induction w with
  | nil => exact ⟨[],.nil _,by simp [Simple]⟩
  | @step x y z k a _ ih =>
    obtain ⟨l,r,s⟩ := ih
    by_cases m : x∈l.map Prod.fst ++ [z]
    · exact suffix r s m
    exact ⟨_,.step a r,List.nodup_cons.mpr ⟨m,s⟩⟩

theorem projection (r : Route (fun a b => G a b ∧ Y a b) x y l) :
    Route G x y l ∧ ∀ e∈l, Y e.1 e.2 := by
  induction r with
  | nil => exact ⟨.nil _,by simp⟩
  | step e _ ih =>
    refine ⟨.step e.1 ih.1,?_⟩
    intro i h
    rcases List.mem_cons.mp h with rfl|m
    · exact e.2
    exact ih.2 _ m

def PathLP (G : V → V → Prop) (cap : V → V → Nat) (b : Nat) (d : V × V) :=
  ∃ F : List (List (V × V)), F.length=b ∧
    (∀ l∈F, Route G d.1 d.2 l ∧ Simple l d.2) ∧
    ∀ x y, count F (fun l => (x,y)∈l) ≤ cap x y

theorem fromSupport {cap : V → V → Nat} (h : Send G cap b d) : PathLP G cap b d := by
  obtain ⟨F,len,uses,load⟩ := h
  have pick : ∀ f : Net V, ∃ l, f∈F →
      Route G d.1 d.2 l ∧ Simple l d.2 ∧ ∀ e∈l, f e.1 e.2 := by
    intro f
    by_cases i : f∈F
    · obtain ⟨_,w⟩ := uses f i
      obtain ⟨l,a,t⟩ := simple w
      obtain ⟨r,u⟩ := projection a
      exact ⟨_,fun _ => ⟨r,t,u⟩⟩
    exact ⟨[],fun z => False.elim (i z)⟩
  let g := fun f => Classical.choose (pick f)
  have p := fun f => Classical.choose_spec (pick f)
  refine ⟨F.map g,by simpa,?_,?_⟩
  · intro l i
    obtain ⟨f,j,rfl⟩ := List.mem_map.mp i
    exact ⟨(p f j).1,(p f j).2.1⟩
  intro x y
  rw [← Dye.flags,Probability.mapped,Dye.flags]
  exact Nat.le_trans (weaker (fun f i m => (p f i).2.2 (x,y) m)) (load _ _)
end Bridge.Clean.Paths
