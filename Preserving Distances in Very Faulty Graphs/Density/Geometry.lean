import Density.Rank
namespace VeryFaulty.Unit.Density
open Finset
variable {K I J U C : Type} [Fintype K]
abbrev Vec (K : Type) := K → ℤ
def sq (x : Vec K) := ∑ k, x k ^ 2
def distSq (x y : Vec K) := ∑ k, (x k - y k)^2

def coeff (x : Vec K) : Option (Option K) → ℤ
  | none => sq x
  | some none => 1
  | some (some k) => -2*x k

def point (r : ℤ) (y : Vec K) : Option (Option K) → ℤ
  | none => 1
  | some none => sq y - r
  | some (some k) => y k

theorem equation (x y : Vec K) (r : ℤ) :
    pair univ (coeff x) (point r y) = 0 ↔ distSq x y = r := by
  have eq : distSq x y = sq x + sq y + ∑ k, -2*x k*y k := by
    unfold distSq sq
    rw [← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl (fun _ _ => by ring)
  rw [eq]
  unfold pair
  rw [Fintype.sum_option,Fintype.sum_option]
  simp only [coeff,point,mul_one,one_mul]
  omega

theorem rigid {x y u v : Vec K} {r w : ℤ} (hw : 0 < w)
    (a : distSq x y = r) (b : distSq u v = r)
    (c : distSq x v = r) (d : distSq u y = r)
    (meet : ∀ k, w*x k + y k = w*u k + v k) : x = u ∧ y = v := by
  suffices e : x = u by
    subst u
    exact ⟨rfl,funext fun k => add_left_cancel (meet k)⟩
  by_contra ne
  have eq (k : K) :
      (x k - v k)^2 + (u k - y k)^2 + 2*w*(x k - u k)^2 =
      (x k - y k)^2 + (u k - v k)^2 := by
    rw [show v k = w*x k + y k - w*u k by have := meet k; omega]
    ring
  have lt : distSq x v + distSq u y < distSq x y + distSq u v := by
    unfold distSq
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_lt_sum
    · intro k _
      rw [← eq]
      exact le_add_of_nonneg_right (by positivity)
    obtain ⟨k,h⟩ := Function.ne_iff.mp ne
    refine ⟨k,mem_univ _,?_⟩
    rw [← eq]
    exact lt_add_of_pos_right _ (mul_pos (by omega) (sq_pos_of_ne_zero (sub_ne_zero.mpr h)))
  omega

/-- Every demand has the same squared displacement. An interior
position remembers its copy and an affine combination of its endpoints.
The active relation may be any subset of the sphere incidences. -/
theorem sphereBound [Fintype I] [Fintype U] (R : I → J → Prop) (lab : I → J → U)
    (x : I → Vec K) (y : J → Vec K) (tag : J → C)
    (hx : Function.Injective x) (hy : Function.Injective (fun j => (tag j,y j)))
    {w r : ℤ} (hw : 0 < w) {T : Finset J}
    (rad : ∀ i j, j ∈ T → R i j → distSq (x i) (y j) = r)
    (record : ∀ i j u v, j ∈ T → v ∈ T → R i j → R u v → lab i j = lab u v →
      tag j = tag v ∧ ∀ k, w*x i k + y j k = w*x u k + y v k)
    {q : ℕ} (dense : Fintype.card I*T.card ≤ q*mass R T) :
    Fintype.card I*T.card ≤ (4*q)^(Fintype.card K+4)*Fintype.card U := by
  have ok : Compatible R lab univ (fun i => coeff (x i)) (fun j => point r (y j)) T := by
    refine ⟨fun i j h p => (equation _ _ _).mpr (rad i j h p),?_⟩
    intro i j u v hj hv p s a b e
    obtain ⟨t,m⟩ := record i j u v hj hv p s e
    obtain ⟨ex,ey⟩ := rigid hw (rad i j hj p) (rad u v hv s)
      ((equation _ _ _).mp a) ((equation _ _ _).mp b) m
    exact ⟨hx ex,hy (Prod.ext t ey)⟩
  simpa only [card_univ,Fintype.card_option] using density R lab ok dense
end VeryFaulty.Unit.Density
