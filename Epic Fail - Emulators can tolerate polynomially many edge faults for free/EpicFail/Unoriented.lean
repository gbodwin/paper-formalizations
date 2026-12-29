import EpicFail.AllThree
noncomputable section
namespace EpicFail.Odd
variable {V : Type*} [DecidableEq V] {H : Edges V} {B : Blocks V}
  {r : Sym2 V → ℕ} {h m D f : ℕ}

/-- Quotient a vertex list by path reversal, then quotient the pair by swapping. -/
def undirected (P : List V) := s(P,P.reverse)
def unordered (P Q : List V) := s(undirected P,undirected Q)
abbrev Meetings (V : Type*) := Finset (Sym2 (Sym2 (List V)))

def Covers (H : Edges V) (r : Sym2 V → ℕ) (B : Blocks V) (h : ℕ) (A : Meetings V) :=
  ∀ P Q, IsMeet H r B h P Q → unordered P Q ∈ A

def ExactMeets (H : Edges V) (r : Sym2 V → ℕ) (B : Blocks V) (h : ℕ) (A : Meetings V) :=
  ∀ e, e ∈ A ↔ ∃ P Q, IsMeet H r B h P Q ∧ unordered P Q = e

theorem exact_meets {S : Finset (List V × List V)} (cap : S.card ≤ m)
    (mem : ∀ P Q, IsMeet H r B h P Q → (P,Q) ∈ S) :
    ∃ A, ExactMeets H r B h A ∧ A.card ≤ m := by
  classical
  let U := S.filter fun a => IsMeet H r B h a.1 a.2
  refine ⟨U.image (fun a => unordered a.1 a.2),?_,
    Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans cap)⟩
  intro e
  constructor
  · intro he
    obtain ⟨⟨P,Q⟩,hm,eq⟩ := Finset.mem_image.mp he
    exact ⟨P,Q,(Finset.mem_filter.mp hm).2,eq⟩
  · rintro ⟨P,Q,hm,rfl⟩
    exact Finset.mem_image.mpr ⟨(P,Q),Finset.mem_filter.mpr ⟨mem P Q hm,hm⟩,rfl⟩

theorem expand {A : Meetings V} (cover : Covers H r B h A) :
    ∃ S : Finset (List V × List V), S.card ≤ 8*A.card ∧
      ∀ P Q, IsMeet H r B h P Q → (P,Q) ∈ S := by
  refine ⟨both A (fun a b => a.toFinset ×ˢ b.toFinset),?_,?_⟩
  · refine (two_bound _ _ (m := 2*2) ?_).trans (by apply le_of_eq; ring)
    intro a b _
    rw [Finset.card_product]
    have cap : ∀ e : Sym2 (List V), e.toFinset.card ≤ 2 := by
      intro e
      induction e using Sym2.inductionOn with
      | _ x y => rw [Sym2.toFinset_mk_eq]; exact Finset.card_le_two
    exact Nat.mul_le_mul (cap _) (cap _)
  intro P Q hp
  apply two_mem (cover P Q hp)
  exact Finset.mem_product.mpr ⟨Sym2.mem_toFinset.mpr (by simp [undirected]),
    Sym2.mem_toFinset.mpr (by simp [undirected])⟩

variable [Fintype V]
theorem all_three (hc : Three.Clean H r B m) :
    ∃ A, ExactMeets H r B 1 A ∧ A.card ≤ 2*(H.card*(2*(m*(2*(m+1)^2)))) := by
  obtain ⟨_,cap,mem⟩ := lemma_four_five hc
  exact exact_meets cap mem

theorem all_odd (simple : ∀ x, s(x,x) ∉ H) (hi : Set.InjOn r (H : Set _))
    (hd : Double H r (2*h+1) B) (sparse : ∀ a ∈ H, (partners B a).card ≤ 4*f)
    (bound : ∀ u, (incident H u).card ≤ 24*D) (pos : 0 < h) (hf : 1 ≤ f) :
    ∃ A, ExactMeets H r B h A ∧ A.card ≤ 2*(meetFactor h * H.card *
        (f^(2*h+1)*D^(2*h+1-3) + f^(h+1)*D^(2*h+1-2))) := by
  obtain ⟨_,cap,mem⟩ := lemma_four_six simple hi hd sparse bound pos hf
  exact exact_meets cap mem

end EpicFail.Odd
