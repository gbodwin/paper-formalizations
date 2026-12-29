import VFTEmulators.RejectPairs
namespace VFTEmulators.Reject
open Finset VFTEmulators.Inter Chrono FilterFan
open scoped Classical ENNReal
noncomputable section
variable {V : Type} [DecidableEq V] {S : Graph V}
  {d f τ : ℕ} {x y u v z : V}

variable {G H : Graph V} {w : Weight V} {c : ℝ≥0∞} {F : Finset V}
def link (G H : Graph V) (w : Weight V) (c : ℝ≥0∞) (a b : V) :=
  Adj G a b ∧ Adj H a b ∧ w a b ≤ c

omit [DecidableEq V] in
theorem stepCost (l : link G H w c x y) (a : x ∉ F) (b : y ∉ F) :
    cost G H w F x y ≤ c :=
  (edge _ a b l.2.1).trans ((edge _ a b l.1).trans l.2.2)

def route (G H : Graph V) (w : Weight V) (c : ℝ≥0∞) (y v : V) (B : Finset V) :=
  (∃ a, B = {a} ∧ link G H w c y a ∧ link G H w c a v) ∨
  (∃ a r, B = {a,r} ∧ link G H w c y a ∧ link G H w c a r ∧ link G H w c r v)

theorem rescue {B : Finset V} (h : route G H w c y v B)
    (clear : Disjoint B F) (hy : y ∉ F) (hv : v ∉ F) :
    cost G H w F y v ≤ 5*c := by
  rcases h with ⟨a,rfl,h1,h2⟩|⟨a,r,rfl,h1,h2,h3⟩
  · have n := disjoint_left.mp clear (mem_singleton_self a)
    apply (tri H _ F y a v).trans
    apply (add_le_add (stepCost h1 hy n) (stepCost h2 n hv)).trans
    rw [← two_mul]
    exact mul_le_mul_left (by norm_num) _
  have n := disjoint_left.mp clear (mem_insert_self a {r})
  have m := disjoint_left.mp clear (mem_insert_of_mem (mem_singleton_self r))
  apply (tri H _ F y a v).trans
  apply (add_le_add (stepCost h1 hy n) ((tri H _ F a r v).trans
    (add_le_add (stepCost h2 n m) (stepCost h3 m hv)))).trans
  rw [show c+(c+c) = 3*c by ring]
  exact mul_le_mul_left (by norm_num) _

theorem exhausted (B : Fin f → Finset V)
    (sep : Pairwise (fun i j => Disjoint (B i) (B j)))
    (all : ∀ i, ¬ Disjoint (B i) F) (sz : F.card ≤ f)
    (out : ∀ i, x ∉ B i) : x ∉ F := by
  choose g mem1 mem2 using fun i => not_disjoint_iff.mp (all i)
  have inj : Function.Injective g := fun i j eq => by
    by_contra ne
    exact disjoint_left.mp (sep ne) (mem1 i) (eq.symm ▸ mem1 j)
  have eq : univ.image g = F := eq_of_subset_of_card_le (by
    intro a h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact mem2 i) (by simpa [card_image_of_injective _ inj] using sz)
  rw [← eq]
  intro m
  obtain ⟨i,_,rfl⟩ := mem_image.mp m
  exact out i (mem1 i)

end
end VFTEmulators.Reject
