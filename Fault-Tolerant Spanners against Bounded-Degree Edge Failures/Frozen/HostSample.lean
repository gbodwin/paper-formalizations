prelude
import Components
namespace Sample
open JointCover
variable {X Y : Type}
noncomputable def bit (p : Prop) : Nat := by
  classical
  exact if p then 1 else 0
@[simp] theorem yes {p : Prop} (h : p) : bit p = 1 := by simp [bit,h]
@[simp] theorem no {p : Prop} (h : ¬ p) : bit p = 0 := by simp [bit,h]

noncomputable def count (xs : List X) (p : X → Prop) := mass xs fun x => bit (p x)

theorem weighted {P : X → Prop} {xs : List X} {w : X → Nat} {a : Nat}
    (h : ∀ x ∈ xs, P x → a ≤ w x) : count xs P * a ≤ mass xs w := by
  rw [count,← mscale]
  apply mono
  intro x hx
  by_cases hp : P x
  · simpa [hp] using h x hx hp
  · simp [hp]

theorem occurrences [DecidableEq Y] {xs ys : List Y} (nd : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length ≤ count ys (fun y => y ∈ xs) := by
  have h := nd.length_le_of_subset (l₂ := ys.filter (fun y => decide (y ∈ xs)))
    (fun y hy => List.mem_filter.mpr ⟨sub hy,by simp [hy]⟩)
  apply Nat.le_trans h
  rw [← Nat.mul_one (ys.filter _).length,← mconst,Moving.portion]
  apply mono
  intro y _
  by_cases hm : y ∈ xs <;> simp [hm]

theorem expectation [DecidableEq Y] {xs : List X} {pool : List Y} {take : X → List Y}
    {n a : Nat} (ok : ∀ x ∈ xs, (take x).Nodup ∧ take x ⊆ pool)
    (marg : ∀ y ∈ pool, count xs (fun x => y ∈ take x)*n ≤ xs.length*a) :
    mass xs (fun x => (take x).length)*n ≤ pool.length*(xs.length*a) := by
  refine Nat.le_trans (Nat.mul_le_mul_right _ (mono (fun x hx =>
    occurrences (ok x hx).1 (ok x hx).2))) ?_
  unfold count
  rw [swapMass xs pool (fun x y => bit (y ∈ take x)),← mscale,← mconst]
  exact mono marg
end Sample

namespace Components
open JointCover Sample
variable {g m f s T L A r i : Nat} {X : Type}

theorem necessary (hm : 1 < m) {H : List (E g m)}
    (h : FaultSpanner id (input g m) H f s) : g*m ≤ H.length*2 := by
  rw [← count_nodes]
  let ends (e : E g m) := [e.1,e.2]
  apply Nat.le_trans _ (length_budget (g := ends) (fun _ _ => Nat.le_refl _))
  apply nodes_nd.length_le_of_subset
  intro v _
  have hp : 0 < ((input g m).filter (MinDegree.star id v)).length := by
    rw [MinDegree.charge]; exact Nat.lt_of_lt_of_le (by omega : 0 < m-1) (degree v)
  obtain ⟨⟨x,y⟩,he⟩ := List.exists_mem_of_length_pos hp
  obtain ⟨he,hi⟩ := List.mem_filter.mp he
  have hn : x ≠ y := fun e => by subst y; exact Nat.lt_irrefl _ ((arc _).mp he).2
  have hs : AtMost id (avoid (input g m) []) 1 (x,y) :=
    single_edge (avoid_iff.mpr ⟨he,by simp⟩) (by decide)
  obtain ⟨l,ht,_,hl⟩ := h.2 [] .nil (fun _ => Nat.zero_le _) x y 1 hs
  let side (u : V g m) := decide (u = v)
  have hc : side x ≠ side y := by
    simp [MinDegree.star] at hi
    rcases hi with rfl|rfl <;> simp [side,hn,Ne.symm hn]
  obtain ⟨⟨a,b⟩,ha,hb⟩ := crosses_trail ht hc
  refine List.mem_flatMap.mpr ⟨(a,b),(avoid_iff.mp (hl _ ha)).1,?_⟩
  by_cases hv : a = v
  · simp [ends,hv]
  by_cases hw : b = v
  · simp [ends,hw]
  simp [crosses,side,hv,hw] at hb

/-- Any additional random bits (even those controlling path selection)
are included in the sample. The event itself tests the length budget. -/
def success (g m L : Nat) (links : Nat) (H : List (E g m)) :=
  H.length ≤ links*L ∧ ∃ f s, FaultSpanner id (input g m) H f s

theorem upper {Y : Type} [DecidableEq Y] {pool : List Y} {q W : Nat}
    {xs : List X} {take : X → List Y} {out : X → List (E g m)}
    (hg : 0 < g) (hm : 1 < m) (hp : pool.length ≤ g*m*m*q)
    (ok : ∀ x ∈ xs, (take x).Nodup ∧ take x ⊆ pool)
    (marg : ∀ y ∈ pool, count xs (fun x => y ∈ take x)*(g*m) ≤ xs.length*(A*W)) :
    count xs (fun x => success g m L (take x).length (out x)) * g ≤ xs.length*(2*L*A*q*W) := by
  let good := fun x => success g m L (take x).length (out x)
  let size := fun x => (take x).length
  have h : count xs good*(g*m) ≤ mass xs (fun x => size x*(2*L)) := by
    apply weighted
    rintro x _ ⟨h,_,_,hs⟩
    apply Nat.le_trans (necessary hm hs)
    exact Nat.le_trans (Nat.mul_le_mul_right 2 h) (Nat.le_of_eq (by unfold size; ac_rfl))
  rw [mscale] at h
  have exp := Nat.le_trans (expectation ok marg) (Nat.mul_le_mul_right _ hp)
  apply Nat.le_of_mul_le_mul_right (c := (g*m)*m) _ (Nat.mul_pos (Nat.mul_pos hg (by omega)) (by omega))
  change count xs good * g * _ ≤ _
  calc
    _ = count xs good*(g*m)*(g*m) := by ac_rfl
    _ ≤ mass xs size*(2*L)*(g*m) := Nat.mul_le_mul_right _ h
    _ = mass xs size*(g*m)*(2*L) := by ac_rfl
    _ ≤ g*m*m*q*(xs.length*(A*W))*(2*L) := Nat.mul_le_mul_right _ exp
    _ = _ := by ac_rfl

theorem obstruction {xs : List X} {take out : X → List (E (r^3) (r^5))}
    (hr : 2 ≤ r)
    (ok : ∀ x ∈ xs, (take x).Nodup ∧ take x ⊆ pairs (r^3) (r^5))
    (marg : ∀ e ∈ pairs (r^3) (r^5),
      count xs (fun x => e ∈ take x)*r^8 ≤ xs.length*(A*r^2)) :
    count xs (fun x => success (r^3) (r^5) L (take x).length (out x))*r ≤
      xs.length*(2*L*A) := by
  have hm : 1 < r^5 := Nat.lt_of_lt_of_le (by decide : 1 < 2^5) (Nat.pow_le_pow_left hr _)
  have h := upper (out := out) (L := L) (Nat.pow_pos (by omega)) hm
    (q := 1) (W := r^2) (A := A) (by simp [count_pairs]) ok
    (by rw [← Nat.pow_add]; exact marg)
  rw [Nat.mul_one,← Nat.mul_assoc] at h
  apply Nat.le_of_mul_le_mul_right (c := r^2) _ (Nat.pow_pos (by omega))
  rw [Nat.mul_assoc _ r, Nat.mul_comm r (r^2),← Nat.pow_succ]
  exact h

theorem scales (hr : 2 ≤ r) (hk : 8 ≤ i) :
    r^3*r^5 = r^8 ∧ (r^2)^4 = r^8 ∧ (r^4)^2 = r^8 ∧
    r^4 < r^5-1 ∧
    Moving.Expansion (graph (g := r^3) (m := r^5)) (Moving.WeightedUnit (fun _ => r^2)) 6 (2^20) 1 i := by
  have h : 2 ≤ r^4 := Nat.le_trans (by decide : 2 ≤ 2^4) (Nat.pow_le_pow_left hr _)
  have e := Nat.mul_le_mul_left (r^4) hr
  refine ⟨by rw [← Nat.pow_add],by rw [← Nat.pow_mul],by rw [← Nat.pow_mul],?_,?_⟩
  · rw [Nat.pow_succ r 4]; omega
  · exact expansion (Nat.pow_le_pow_right (by omega) (by decide)) (by decide) hk
end Components
