import SubsetFT.RectangleInput
namespace SubsetFT.Layers
open Rect Attach
variable {n g : Nat}

/-- A vertex is in position a on some optimal demanded route. -/
def Position (F : Box n g) (v : Fin n) (a : Nat) :=
  ∃ s ∈ F.S, ∃ t ∈ F.T, ∃ b, Walk F.G (unit n) s v a ∧
    Walk F.G (unit n) v t b ∧ a+b = F.d s t

def Flat (F : Box n g) :=
  ∀ s ∈ F.S, ∀ t ∈ F.T, ∀ u ∈ F.S, ∀ v ∈ F.T, F.d s t ≤ F.d u v

/-- L156–158 for rectangular demands. Recombining the prefixes and
suffixes at a shared vertex makes the layer independent of both ends. -/
theorem unique (F : Box n g) (h : Flat F) (v : Fin n) {a c : Nat}
    (p : Position F v a) (q : Position F v c) : a = c := by
  obtain ⟨s,hs,t,ht,b,l,r,e⟩ := p
  obtain ⟨u,hu,w,hw,d,k,j,f⟩ := q
  have x := Nat.le_trans (h s hs t ht u hu t ht) ((F.opt u hu t ht).2 (k.append r))
  have y := Nat.le_trans (h u hu w hw s hs w hw) ((F.opt s hs w hw).2 (l.append j))
  omega

/-- Only edges on demanded geodesics are constrained. Every occurrence
at a split of a shortest walk has layer equal to its prefix length. -/
theorem characterization (F : Box n g) :
    Flat F ↔ ∃ D : Nat, ∃ L : Fin n → Nat,
      (∀ s ∈ F.S, L s = 0) ∧ (∀ t ∈ F.T, L t = D) ∧
      (∀ v a, Position F v a → L v = a) := by
  have first : ∀ s ∈ F.S, ∀ t ∈ F.T, Position F s 0 := by
    intro s hs t ht
    exact ⟨s,hs,t,ht,_,.nil,(F.opt s hs t ht).1,Nat.zero_add _⟩
  have last : ∀ s ∈ F.S, ∀ t ∈ F.T, Position F t (F.d s t) :=
    fun s hs t ht => ⟨s,hs,t,ht,0,(F.opt s hs t ht).1,.nil,Nat.add_zero _⟩
  constructor
  · intro h
    obtain ⟨s,hs⟩ := List.exists_mem_of_ne_nil _ F.ns
    obtain ⟨t,ht⟩ := List.exists_mem_of_ne_nil _ F.nt
    have each : ∀ v, ∃ i, ∀ a, Position F v a → i = a := by
      intro v
      by_cases k : ∃ a, Position F v a
      · obtain ⟨i,p⟩ := k
        exact ⟨i,fun _ q => unique F h v p q⟩
      exact ⟨0,fun a p => False.elim (k ⟨a,p⟩)⟩
    refine ⟨F.d s t,fun v => Classical.choose (each v),fun u hu =>
      Classical.choose_spec (each u) _ (first u hu t ht),?_,fun v => Classical.choose_spec (each v)⟩
    intro v hv
    exact (Classical.choose_spec (each v) _ (last s hs v hv)).trans
      (Nat.le_antisymm (h s hs v hv s hs t ht) (h s hs t ht s hs v hv))
  rintro ⟨D,L,_,endAt,lay⟩ s hs t ht u hu v hv
  rw [← lay _ _ (last s hs t ht),← lay _ _ (last u hu v hv),endAt t ht,endAt v hv]
  exact Nat.le_refl _

/-- K4 with a 2-by-2 rectangle. Even when every vertex is demanded,
the unused edges prevent strict layering of the whole input graph. -/
def complete : Box 4 0 where
  G := fun u v => u ≠ v
  S := [0,1]
  T := [2,3]
  d := fun _ _ => 1
  ns := by decide
  nt := by decide
  opt := by
    intro s hs t ht
    have ne := (show ∀ s ∈ ([0,1] : List (Fin 4)), ∀ t ∈ ([2,3] : List (Fin 4)), s ≠ t
      by decide) s hs t ht
    refine ⟨.step .nil ne,?_⟩
    intro d p
    cases p with
    | nil => contradiction
    | step => exact Nat.succ_le_succ (Nat.zero_le _)
  gap := fun _ _ _ _ _ _ _ _ => Nat.le_refl _

theorem obstruction : Flat complete ∧ ¬ ∃ L : Fin 4 → Nat,
    (∀ s ∈ complete.S, L s = 0) ∧
    (∀ u v, complete.G u v → L u + 1 = L v ∨ L v + 1 = L u) := by
  refine ⟨fun _ _ _ _ _ _ _ _ => Nat.le_refl _,?_⟩
  rintro ⟨L,h,e⟩
  have a := h 0 (by decide)
  have b := h 1 (by decide)
  have := e 0 1 (by exact (show (0 : Fin 4) ≠ 1 by decide))
  omega
end SubsetFT.Layers

namespace SubsetFT.Layers
open Rect
/-- Equal distances need not even layer the demanded paths in the
absence of the rectangular condition. Every chain edge is used. -/
def line : Rel 5 := fun i j => j.val = i.val + 1

theorem shifted :
    Best line (unit 5) 0 3 3 ∧ Best line (unit 5) 1 4 3 ∧
    ¬ ∃ L : Fin 5 → Nat, L 0 = 0 ∧ L 1 = 0 ∧
      ∀ u v, line u v → L v = L u + 1 := by
  have cost : ∀ {s t : Fin 5} {d}, Walk line (unit 5) s t d → t.val = s.val + d := by
    intro s t d p
    induction p with
    | nil => rfl
    | step _ e ih => rw [show _ = _ from e,ih,Nat.add_assoc]
  have path : Walk line (unit 5) 0 3 3 :=
    .step (.step (.step .nil (show line 0 1 from rfl)) (show line 1 2 from rfl)) rfl
  have q : Walk line (unit 5) 1 4 3 :=
    .step (.step (.step .nil (show line 1 2 from rfl)) (show line 2 3 from rfl)) rfl
  refine ⟨⟨path,?_⟩,⟨q,?_⟩,?_⟩
  · intro d p
    have := cost p
    omega
  · intro d p
    have := cost p
    omega
  rintro ⟨L,a,b,e⟩
  have := e 0 1 rfl
  omega
end SubsetFT.Layers
