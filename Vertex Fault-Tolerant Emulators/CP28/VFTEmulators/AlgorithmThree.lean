import VFTEmulators.FinderWork
namespace VFTEmulators.Finder
open Finset
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {G H : Graph V} {F A : Finset V}
    {x y : V} {f k t : ℕ}
local notation "N" => Fintype.card V

theorem terminal (hxy : x ≠ y) (he : ¬Adj H x y) (fuel : ℕ)
    (enough : N < F.card + fuel) (hx : x ∉ F) (hy : y ∉ F) :
    let R := (loop G H x y t fuel F).1
    x ∉ R ∧ y ∉ R ∧ ¬cost G H unitW R x y ≤ t := by
  induction fuel generalizing F with
  | zero => have := F.card_le_univ;omega
  | succ i ih =>
    rw [loop]
    dsimp only
    split
    · rename_i e;exact ⟨hx,hy,miss e⟩
    · rename_i S e
      have a := (advance hxy he (found e)).1
      exact ih (by omega) (by simp [interior,hx]) (by simp [interior,hy])

theorem quota (hxy : x ≠ y) (he : ¬Adj H x y) (fuel : ℕ)
    (hx : x ∉ A) (hy : y ∉ A) (long : ¬cost G H unitW A x y ≤ t) :
    (loop G H x y t fuel F).1.card ≤ F.card + (t-1)*(A \ F).card := by
  induction fuel generalizing F with
  | zero => simp [loop]
  | succ i ih =>
    rw [loop]
    dsimp only
    split
    · exact Nat.le_add_right ..
    · rename_i S e
      have h := found e
      have h1 := (advance hxy he h).2
      have h2 := charged h hx hy long
      have h3 := Nat.mul_le_mul_left (t-1) h2
      rw [Nat.mul_succ] at h3
      have h4 := card_union_le F (interior S x y)
      exact (ih (F := F ∪ interior S x y)).trans (by omega)

def algorithm3 (G H : Graph V) (x y : V) (k f : ℕ) : Bool × ℕ :=
  if x ≠ y ∧ s(x,y) ∈ H then (false,1)
  else
    let r := loop G H x y (2*k-1) (N+1) ∅
    (decide (r.1.card ≤ (2*k-2)*f),r.2+4)

theorem lemma_4_1 (G H : Graph V) (x y : V) (k f : ℕ) :
    (algorithm3 G H x y k f).2 ≤ (N+1)*(queryBound N (2*k-1)+2)+5 := by
  unfold algorithm3
  split
  · simp only;omega
  have h := loop_bound G H x y (2*k-1) (N+1) ∅
  dsimp only
  omega

theorem lemma_4_2 (hxy : x ≠ y)
    (close : ∀ F : Finset V, F.card ≤ (2*k-2)*f → x ∉ F → y ∉ F →
      cost G H unitW F x y ≤ (↑(2*k-1 : ℕ))) :
    (algorithm3 G H x y k f).1 = false := by
  unfold algorithm3
  split
  · rfl
  rename_i he
  have d := terminal (G := G) (F := ∅) (t := 2*k-1) hxy he (N+1)
    (by simp) (by simp) (by simp)
  exact decide_eq_false (fun h => d.2.2 (close _ h d.1 d.2.1))

theorem lemma_4_3 (g : Adj G x y) (hk : 1 ≤ k) (ha : A.card ≤ f)
    (hx : x ∉ A) (hy : y ∉ A) (long : ¬cost G H unitW A x y ≤ (↑(2*k-1 : ℕ))) :
    (algorithm3 G H x y k f).1 = true := by
  unfold algorithm3
  split
  · rename_i e
    have h : 1 ≤ 2*k-1 := by omega
    have h1 : cost G H unitW A x y ≤ 1 :=
      (edge _ hx hy e).trans (edge unitW hx hy g)
    exact False.elim (long (h1.trans (by exact_mod_cast h)))
  rename_i he
  apply decide_eq_true
  have h := quota (F := ∅) g.1 he (N+1) hx hy long
  simpa [Nat.sub_sub] using h.trans (by
    simp only [card_empty,zero_add,sdiff_empty]
    exact Nat.mul_le_mul_left _ ha)
end
end VFTEmulators.Finder
