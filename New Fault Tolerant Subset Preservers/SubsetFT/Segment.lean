import SubsetFT.MultiTarget
namespace SubsetFT.Path
open Directed Sharp Rect Scale Std
variable {n : Nat} {A : Type} [Zero A] [Add A] [LE A] [Scale A]
variable {s t x y u v : Fin n} {G : Rel n} {p : Fin n → Fin n}
variable {a b c : A} {w : Cost n A} {H : Edges n} {X S W : Hit.V n}

structure Plan (n : Nat) (A : Type) [Zero A] [Add A] [LE A] [Scale A] where
  G : Rel n
  w : Cost n A
  s : Fin n
  p : Fin n → Fin n
  H : Edges n
  pos : Positive G w
  out : Out G (tree G p) w s
  ct : ∀ i j, tree G p i j → (i,j) ∈ H

namespace Plan
variable {F : Plan n A}
abbrev anc (F : Plan n A) := Below F.G F.w F.s F.p
abbrev C (F : Plan n A) (x : Fin n) := cut F.G (.vertex x)
abbrev J (F : Plan n A) (t : Fin n) := avoid F.G (fun i => F.anc i t)
abbrev store (F : Plan n A) (x : Fin n) (Z : Edges n) :=
  cut (keep F.G (Z ++ F.H)) (.vertex x)
abbrev goal (F : Plan n A) (x t : Fin n) (Z : Edges n) :=
  Supports F.G F.w F.s t (.vertex x) (Z ++ F.H)

theorem growStore {Z D : Edges n} (h : Z ⊆ D) : Sub (F.store x Z) (F.store x D) :=
  fun _ _ e => ⟨⟨e.1.1,(List.mem_append.mp e.1.2).elim
    (fun i => List.mem_append_left _ (h i)) (fun i => List.mem_append_right _ i)⟩,e.2⟩
theorem growGoal {Z D : Edges n} (h : Z ⊆ D) (g : F.goal x t Z) : F.goal x t D := by
  intro d r
  obtain ⟨_,k,l⟩ := g d r
  exact ⟨_,k.mono (growStore h),l⟩
theorem forget {Z : Edges n} : Sub (F.store x Z) (F.C x) := fun _ _ e => ⟨e.1.1,e.2⟩
theorem avoids (xt : F.anc x t) : Sub (F.J t) (F.C x) :=
  fun _ _ e => ⟨e.1,fun eq => e.2.1 (eq.symm ▸ xt),fun eq => e.2.2 (eq.symm ▸ xt)⟩

theorem easy {Z : Edges n} (h : ¬ F.anc x v) (r : Walk (F.C x) F.w F.s v a) :
    Within (F.store x Z) F.w F.s v a := by
  have k : Via F.G (tree F.G F.p) F.w F.s v (.vertex x) :=
    Classical.byContradiction (fun bad => h (belongs (dV := true) F.pos F.out ⟨⟨_,r⟩,bad⟩))
  exact k.route r F.out.1 (fun _ _ e => List.mem_append_right _ (F.ct _ _ e))

/-- A partial detour recorded by its two cuts. The ends already include
the boundary arcs in H₀, or in an explicit list of extra arcs Z. -/
def Trip (F : Plan n A) (x t : Fin n) (P : A → A → Prop) (Z : Edges n) :=
  ∃ (u v : Fin n) (a b c : A), Walk (F.store x Z) F.w F.s u a ∧
    Walk (F.J t) F.w u v b ∧ Walk (F.store x Z) F.w v t c ∧
    Best (F.C x) F.w F.s t (a+b+c) ∧ P a b

theorem complete {Z : Edges n} (l : Walk (F.store x Z) F.w F.s u a)
    (r : Walk (F.store x Z) F.w v t c) (best : Best (F.C x) F.w F.s t (a+b+c))
    (m : Walk (F.store x Z) F.w u v b) : F.goal x t Z := by
  rintro _ ⟨_,q,k⟩
  exact ⟨_,(l.append m).append r,le_trans (best.2 q) k⟩

theorem after (xy : F.anc x y) (yt : F.anc y t) (ne : y ≠ x) :
    Via F.G (tree F.G F.p) F.w y t (.vertex x) := by
  obtain ⟨a,b,sx,q,sy⟩ := xy
  obtain ⟨_,c,sy',r,st⟩ := yt
  refine ⟨_,st.right sy'.1 (r.mono F.out.1),?_⟩
  apply Classical.byContradiction
  intro no
  obtain ⟨_,_,back,tail,eq⟩ := split_walk r (fun i j e miss =>
    vertexMark x i j (fun live' => miss ⟨e,live'⟩)) no
  rw [sy'.unique sy,eq,← assoc] at st
  have k := (shift _ _ _).mp (st.2 (sx.1.append (tail.mono F.out.1)))
  have le : a+b ≤ a := le_trans (grow ((back.mono F.out.1).ge F.pos)) k
  exact ne (walkZero F.pos (q.mono F.out.1) (leftShift.mp (by rwa [add_zero]))).symm
end Plan
end SubsetFT.Path
