import FoldRoad
set_option autoImplicit false
namespace Bridge.Clean.Hop.Core
open Time.Nest.Scale
variable {P V : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p k T m d H : Nat} {r q a : P} {x y z u v w : V}
  {f : V → V} {l t b : List P} {c g h : List V}


def Linked (E : Edge P V) (f : V → V) (b : List P) (owner : P → V) :=
  ∀ ⦃x y⦄, f x=f y → ∃ l, Run E l x y ∧ l.Nodup ∧ ∀ q ∈ l, q ∈ b ∧ owner q=f x

variable {owner : P → V}

theorem concatRun (a : Run E l x y) (d : Run E t y z) : Run E (l++t) x z := by
  induction a with
  | nil => exact d
  | step e _ ih => exact .step e (ih d)

theorem expand (link : Linked E f b owner) (a : Road E f l c x y)
    (nd : l.Nodup) (simple : (c++[f y]).Nodup) (unused : ∀ q ∈ l, q ∉ b) :
    ∃ t, Run E t x y ∧ t.Nodup ∧ ∀ q ∈ t, q ∈ l ∨ q ∈ b ∧ owner q ∈ c++[f y] := by
  induction a with
  | stay e =>
    obtain ⟨t,g,n,m⟩ := link e
    exact ⟨t,g,n,fun q h => .inr ⟨(m q h).1,by simp [(m q h).2,e]⟩⟩
  | @go x y z u r l c eq e t ih =>
    obtain ⟨no,n⟩ := List.nodup_cons.mp nd
    obtain ⟨off,nc⟩ := List.nodup_cons.mp simple
    obtain ⟨i,run,o,m⟩ := link eq
    obtain ⟨j,path,p,k⟩ := ih n nc (fun _ h => unused _ (List.mem_cons_of_mem _ h))
    refine ⟨_,concatRun run (.step e path),List.nodup_append.mpr
      ⟨o,List.nodup_cons.mpr ⟨?_,p⟩,?_⟩,?_⟩
    · intro h
      exact (k _ h).elim no (fun a => unused _ (by simp) a.1)
    · intro q h w g same
      subst w
      have ex := m q h
      rcases List.mem_cons.mp g with rfl|g
      · exact unused _ (by simp) ex.1
      rcases k _ g with a|a
      · exact unused _ (List.mem_cons_of_mem _ a) ex.1
      exact off (ex.2 ▸ a.2)
    intro q h
    rcases List.mem_append.mp h with a|a
    · exact .inr ⟨(m q a).1,List.mem_cons.mpr (.inl (m q a).2)⟩
    rcases List.mem_cons.mp a with rfl|a
    · exact .inl (by simp)
    exact (k _ a).imp (List.mem_cons_of_mem _) (fun h => ⟨h.1,List.mem_cons_of_mem _ h.2⟩)

end Bridge.Clean.Hop.Core
