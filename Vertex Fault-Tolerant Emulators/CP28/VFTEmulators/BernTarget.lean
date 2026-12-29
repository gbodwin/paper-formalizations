import VFTEmulators.BernTail
namespace VFTEmulators.Bern
open Finset
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 600000

variable {V : Type} [DecidableEq V] [Fintype V] {G : Graph V} {N : V → Finset V}
  {x y : V} {F : Finset V} {d f : ℕ}
local notation "n₀" => Fintype.card V

def box (L R : Finset V) := (L ×ˢ R).image fun p => s(p.1,p.2)
omit [Fintype V] in
theorem sizeBox {L R : Finset V} (h : Disjoint L R) :
    (box L R).card = L.card*R.card := by
  unfold box
  rw [card_image_of_injOn,card_product]
  rintro ⟨a,b⟩ m ⟨c,e⟩ k q
  rcases Sym2.eq_iff.mp q with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  exact (disjoint_left.mp h (mem_product.mp m).1 (mem_product.mp k).2).elim
theorem coinBox {L R : Finset V} (h : Disjoint L R) : box L R ⊆ coins V := by
  intro e m
  obtain ⟨⟨i,j⟩,g,rfl⟩ := mem_image.mp m
  have ne : i ≠ j := by
    have k := mem_product.mp g
    exact fun eq => disjoint_left.mp h k.1 (eq.symm ▸ k.2)
  simpa [coins] using ne

theorem goodPick (ok : Legal G d N) (x : V) {i : V} (hi : i ∈ N x) :
    Adj G x i ∧ Adj (scaffold N) x i := by
  have g := mem_nbr.mp ((ok x).1 hi)
  exact ⟨g,g.1,mem_biUnion.mpr ⟨x,mem_univ _,mem_image_of_mem _ hi⟩⟩
theorem light (ok : Legal G d N) (x y : V) (e : Adj G x y)
    (l : ¬dense G d x) : Adj (scaffold N) x y := by
  have h := ok x
  have eq := eq_of_subset_of_card_le h.1 (h.2.symm ▸ (min_eq_right (le_of_not_gt l)).ge)
  exact (goodPick ok x (by rw [eq];exact mem_nbr.mpr e)).2
theorem leftCount (ok : Legal G d N) (large : 2*f ≤ d) (hf : F.card ≤ f)
    (dx : dense G d x) : d ≤ 2*(N x \ F).card := by
  have h := (ok x).2
  rw [min_eq_left (le_of_lt dx)] at h
  have m : (N x).card ≤ (N x \ F).card + F.card := card_le_card_sdiff_add_card
  omega
def valid (G : Graph V) (N : V → Finset V) (F : Finset V) (x y : V) (A : Graph V) :=
  cost G (output N A) unitW F x y ≤ dist G unitW F x y + 4
theorem viaBox (ok : Legal G d N) (hx : x ∉ F) (hy : y ∉ F)
    {i j : V} (hi : i ∈ N x \ F) (hj : j ∈ N y \ F)
    {A : Graph V} (link : i = j ∨ s(i,j) ∈ A) : valid G N F x y A := by
  obtain ⟨a,b⟩ := mem_sdiff.mp hi
  obtain ⟨c,e⟩ := mem_sdiff.mp hj
  obtain ⟨g,h⟩ := goodPick ok _ a
  obtain ⟨k,l⟩ := goodPick ok _ c
  apply plus_four hx b e hy g (h.mono subset_union_left) k (l.mono subset_union_left)
  by_cases eq : i = j
  · exact .inl eq
  exact .inr ⟨eq,mem_union_right _ (link.resolve_left eq)⟩

end
end VFTEmulators.Bern
