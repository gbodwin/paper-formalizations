import VeryFaulty.Metric

namespace VeryFaulty.Unit
open Finset Sum
structure Frame (V I J : Type) where
  S : Tree
  T : Tree
  u : I ↪ S.L
  v : J ↪ T.L
  X : I → V
  Y : J → V

namespace Frame
variable {V I J : Type} (A : Frame V I J)
abbrev N := (A.S.V ⊕ V) ⊕ A.T.V
abbrev s : A.N := inl (inl A.S.root)
abbrev t : A.N := inr A.T.root
abbrev middle (x : V) : A.N := inl (inr x)
variable [DecidableEq V] [Fintype I] [Fintype J]
def L := univ.image fun i => (A.S.leaf (A.u i),A.X i)
def R := univ.image fun j => ((inr (A.Y j) : A.S.V ⊕ V),A.T.leaf (A.v j))
def graph (K : Edges V) : Edges A.N := join (join A.S.graph K A.L) A.T.graph A.R
def query (F : Edges A.S.V) (D : Edges A.T.V) : Edges A.N := fail (fail F ∅) D
def inside (K : Edges V) (H : Edges A.N) := restrict A.middle H K

variable {K : Edges V} {H : Edges A.N}
theorem clean (hs : Clean A.S.graph) (ht : Clean A.T.graph) (hk : Clean K) : Clean (A.graph K) :=
  clean_join (clean_join hs hk) ht

omit [Fintype I] [Fintype J] in
theorem inside_card : (A.inside K H).card ≤ H.card :=
  restrict_card (fun _ _ h => inr.inj (inl.inj h))

theorem project (sub : H ⊆ A.graph K) : H ⊆ A.graph (A.inside K H) := by
  rintro ⟨((x|x)|x),((y|y)|y)⟩ h <;> have hh := sub h <;>
    simp only [graph,jl,jr,jc,jn] at hh ⊢
  all_goals first | exact hh | exact mem_filter.mpr ⟨hh,h⟩

variable {F : Edges A.S.V} {D : Edges A.T.V} {h k a b g l : ℕ} {i : I} {j : J}

theorem legal (p : Ready A.S (A.u i) F a h g) (q : Ready A.T (A.v j) D b k g) :
    A.query F D ⊆ A.graph K ∧ (A.query F D).card ≤ h+k := by
  refine ⟨fail_sub (fail_sub p.1 (empty_subset _)) q.1,fail_card.trans ?_⟩
  exact Nat.add_le_add (fail_card.trans (by simpa using p.2.1)) q.2.1

theorem short (p : Ready A.S (A.u i) F a h g) (q : Ready A.T (A.v j) D b k g)
    (r : Walk K one (A.X i) (A.Y j) l) :
    Walk (A.graph K \ A.query F D) one A.s A.t (a+1+l+1+b) := by
  have he : (A.S.leaf (A.u i),A.X i) ∈ A.L := mem_image.mpr ⟨i,mem_univ _,rfl⟩
  have he' : (inr (A.Y j),A.T.leaf (A.v j)) ∈ A.R := mem_image.mpr ⟨j,mem_univ _,rfl⟩
  exact survive (survive p.2.2.1 (show Walk (K \ ∅) one (A.X i) (A.Y j) l by simpa) he)
    q.2.2.1.reverse he'

theorem shield (p : Ready A.S (A.u i) F a h g) (q : Ready A.T (A.v j) D b k g)
    (sep : Separated K A.X A.Y l) (far : Far K (A.X i) (A.Y j) (l+g)) :
    ∃ φ, Feasible (A.graph K \ A.query F D) one φ ∧ φ A.s = 0 ∧ φ A.t = a+1+l+1+b+g := by
  obtain ⟨μ,hμ,hx,hy,hl,hr,hmax⟩ := core_potential sep i j far
  obtain ⟨α,ha,h0,hu,_⟩ := labels A.u i p (fun x => μ (A.X x)) hx hl
  obtain ⟨β,hb,h1,hv,hcap⟩ := labels A.v j q (fun y => l+g-μ (A.Y y))
    (by simp [hy]) (fun y => by have := hr y; omega)
  let M := fun z => a+1+μ z
  let B := fun y => a+1+l+1+b+g-β y
  have hM : Feasible (K \ ∅) one M := by
    intro x y he
    have := hμ (sdiff_subset he)
    simp only [M,one] at this ⊢; omega
  have hB : Feasible (A.T.graph \ D) one B := by
    intro x y he
    have := hb he
    simp only [B,one] at this ⊢; omega
  refine ⟨Sum.elim (Sum.elim α M) B,combine (combine ha hM ?_) hB ?_,h0,?_⟩
  · intro x y he
    obtain ⟨r,_,heq⟩ := mem_image.mp he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
    simp only [hu,M]; omega
  · intro x y he
    obtain ⟨r,_,heq⟩ := mem_image.mp he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
    have := hmax (A.Y r)
    simp only [Sum.elim_inr,B,M,hv]; omega
  · simp [t,B,h1]

end Frame
end VeryFaulty.Unit
