import PartialEFT.Stabilizer
namespace PartialEFT.Suzuki.Return
open scoped Pointwise
variable {K : Type} [Field K] (T : Twist K)

theorem move_add (M : Op) (x y : Space K) :
    move M (x+y) = move M x + move M y := by
  funext j
  change ((M j.val).map (fun i => atSlot x i + atSlot y i)).sum = _
  rw [List.sum_map_add]
  rfl

theorem word_add (r : List (Generator K)) (x y : Space K) :
    word T r (x+y) = word T r x + word T r y := by
  induction r with
  | nil => rfl
  | cons g r ih =>
    rw [word,word,word,ih]
    cases g with
    | R | S | L | X => exact move_add _ _ _
    | D a b s _ _ _ =>
      funext j
      simp only [act,diagonal,Pi.add_apply,mul_add]

def pencil (d : Direction K) : Set (Space K) :=
  {z | Supported five z ∧ ∃ s : K, coordinates z = s • T.ray d}

theorem decomposition {x : Space K} (h : x ∈ axes K 2) :
    x = x 0 • unit K 0 + x 1 • unit K 1 := by
  funext j
  by_cases a : j=0
  · subst j; simp [unit]
  by_cases b : j=1
  · subst j; simp [unit]
  have u : j.val ≠ 0 := fun t => a (Fin.ext t)
  have v : j.val ≠ 1 := fun t => b (Fin.ext t)
  simp [unit,u,v,h j (by omega)]

theorem coord_mix (s t : K) (y : Space K) :
    coordinates (s • unit K 0 + t • y) = t • coordinates y := by
  simp [coordinates,unit]

theorem mix_unique {z y : Space K} (hz : Supported five z) (hy : Supported five y)
    (s t : K) (e : coordinates z = t • coordinates y) (h : s + t*y 0 = z 0) :
    s • unit K 0 + t • y = z := by
  simp only [coordinates,Prod.smul_mk,smul_eq_mul,Prod.mk.injEq] at e
  funext j
  by_cases c : j=0
  · subst j; simpa [unit] using h
  have u : j.val ≠ 0 := fun t => c (Fin.ext t)
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,unit,ite_eq_right u,mul_zero,zero_add]
  by_cases f : five j.val = false
  · rw [hz j f,hy j f,mul_zero]
  have o : j=1 ∨ j=10 ∨ j=11 ∨ j=19 := by
    simp [five] at f
    omega
  rcases o with rfl|rfl|rfl|rfl <;> exact (by symm; tauto)

variable [CharP K 2] [Finite K]

theorem mix (g : ambient T) {a : K} (ha : g • unit K 0 = a • unit K 0) (s t : K) :
    g • (s • unit K 0 + t • unit K 1) =
      (s*a) • unit K 0 + t • (g • unit K 1) := by
  obtain ⟨r,e⟩ := realization T g
  rw [e] at ha
  rw [e,e,word_add,word_scalar,word_scalar,ha,mul_smul]

theorem plane_eq (g : ambient T) (hg : g • axes K 1 = axes K 1) (d : Direction K)
    {u : K} (hu : u ≠ 0) (h : coordinates (g • unit K 1) = u • T.ray d) :
    g • axes K 2 = pencil T d := by
  obtain ⟨a,na,ha⟩ := apex T g hg
  have hy := (stabilizer T g hg).1
  ext z
  rw [Set.mem_smul_set]
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [decomposition hx,mix T g ha]
    refine ⟨?_,x 1*u,?_⟩
    · intro j hj
      have b : j.val ≠ 0 := by intro r; simp [five,r] at hj
      simp [unit,b,hy j hj]
    · rw [coord_mix,h,mul_smul]
  · rintro ⟨hz,t,ht⟩
    let y := g • unit K 1
    let c := t/u
    let b := (z 0 - c*y 0)/a
    refine ⟨b • unit K 0 + c • unit K 1,?_,?_⟩
    · intro j hj
      simp [unit,show j.val ≠ 0 by omega,show j.val ≠ 1 by omega]
    · rw [mix T g ha]
      apply mix_unique hz hy
      · rw [ht,h,← mul_smul,div_mul_cancel₀ _ hu]
      · exact (show b*a+c*y 0=z 0 by rw [show b*a=z 0-c*y 0 from div_mul_cancel₀ _ na,
          sub_add_cancel])

theorem no_extra (g : ambient T) (hg : g • axes K 1 = axes K 1) :
    ∃ d, g • axes K 2 = pencil T d := by
  obtain ⟨_,d,u,hu,h⟩ := stabilizer T g hg
  exact ⟨d,plane_eq T g hg d hu h⟩

end PartialEFT.Suzuki.Return
