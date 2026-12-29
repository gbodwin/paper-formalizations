import PartialEFT.Pencil
namespace PartialEFT.Suzuki.Return
open scoped Pointwise
variable {K : Type} [Field K] (T : Twist K)

theorem column : ∀ j : Fin 26,
    (rho j.val).filter (fun s => s%26 == 0) = (if j.val=0 then [0] else []) ∧
    (short j.val).filter (fun s => s%26 == 0) = (if j.val=0 then [0] else []) := by
  decide +kernel

theorem col_fix {M : Op} (h : ∀ j : Fin 26,
    (M j.val).filter (fun s => s%26 == 0) = (if j.val=0 then [0] else [])) :
    move M (unit K 0) = unit K 0 := by
  funext j
  change total (atSlot (unit K 0)) (M j.val) = _
  rw [← trim _ (fun s => s%26 == 0) _ (by intro t ht; simp [atSlot,slot,unit,beq_eq_false_iff_ne.mp ht]),h]
  split <;> simp_all [total,atSlot,unit,slot]

theorem diagonal_fix (a b s : K) (ha : a ≠ 0) (hb : b ≠ 0) (hs : s ≠ 0) :
    ∃ k : K, k ≠ 0 ∧ diagonal T a b s (unit K 0) = k • unit K 0 := by
  refine ⟨s*character T a b (weight 0),?_,?_⟩
  · have aa : T.aut a ≠ 0 := by simpa using ha
    have bb : T.aut b ≠ 0 := by simpa using hb
    simp [character,ha,hb,hs,aa,bb]
  · funext j
    by_cases h : j.val=0 <;> simp [unit,diagonal,h]

theorem rotate (y : Space K) : coordinates (move rho y) = Twist.flip (coordinates y) := by
  change (y 1+0,y 10+0,y 11+0,y 19+0) = (y 1,y 10,y 11,y 19)
  simp

theorem shear (y : Space K) : coordinates (move short y) = Twist.short (coordinates y) := by
  change (y 19+0,y 11+(y 19+0),y 10+(y 11+0),y 1+(y 10+(y 11+(y 19+0)))) =
    (y 19,y 11+y 19,y 10+y 11,y 1+y 10+y 11+y 19)
  simp [add_assoc]

theorem dilate (u : K) (hu : u ≠ 0) (y : Space K) :
    coordinates (diagonal T u⁻¹ 1 (u^2*T.aut u^2) y) = T.torus u (coordinates y) := by
  have nz : T.aut u ≠ 0 := by simpa using hu
  let s := u^2*T.aut u^2
  change (s*character T u⁻¹ 1 ⟨2,2,1,1⟩*y 19,s*character T u⁻¹ 1 ⟨3,1,3,0⟩*y 11,
    s*character T u⁻¹ 1 ⟨1,2,1,2⟩*y 10,s*character T u⁻¹ 1 ⟨2,1,3,1⟩*y 1) =
    (y 19,T.aut u/u*y 11,u*y 10,T.aut u*y 1)
  simp only [s,character,map_inv₀,map_one,one_pow,Prod.mk.injEq]
  field_simp
  trivial

theorem rescale (s : K) (y : Space K) :
    coordinates (diagonal T 1 1 s y) = s • coordinates y := by
  simp [coordinates,diagonal,character]

variable [CharP K 2] [Finite K]

def Obtained (z : Twist.Four K) :=
  ∃ g : ambient T, g • axes K 1 = axes K 1 ∧ coordinates (g • unit K 1) = z

theorem fixed_one (g : ambient T) {a : K} (ha : a ≠ 0)
    (h : g • unit K 0 = a • unit K 0) : g • axes K 1 = axes K 1 := by
  obtain ⟨r,e⟩ := realization T g
  rw [e] at h
  ext z
  rw [Set.mem_smul_set]
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [e,axis0 hx,word_scalar,h]
    intro j hj
    simp [unit,show j.val ≠ 0 by omega]
  · intro hz
    refine ⟨(z 0/a) • unit K 0,?_,?_⟩
    · intro j hj
      simp [unit,show j.val ≠ 0 by omega]
    · rw [e,word_scalar,h,← mul_smul,div_mul_cancel₀ _ ha]
      exact (axis0 hz).symm

theorem extend {z : Twist.Four K} (h : Obtained T z) (m : Generator K)
    (fix : ∃ a : K, a ≠ 0 ∧ act T m (unit K 0) = a • unit K 0)
    (f : Twist.Four K → Twist.Four K)
    (eval : ∀ y, coordinates (act T m y) = f (coordinates y)) : Obtained T (f z) := by
  obtain ⟨g,hg,rfl⟩ := h
  obtain ⟨a,ha,u⟩ := fix
  let k : ambient T := ⟨perm T m, Subgroup.subset_closure ⟨m,rfl⟩⟩
  have hk := fixed_one T k ha u
  exact ⟨k*g,by rw [mul_smul,hg,hk],by rw [mul_smul]; exact eval _⟩

theorem lift {z : Twist.Four K} (h : T.Reach z) : Obtained T z := by
  induction h with
  | base =>
    refine ⟨1,one_smul _ _,?_⟩
    rw [one_smul]
    simp [coordinates,unit]
  | turn _ ih =>
    exact extend T ih .R ⟨1,one_ne_zero,by rw [one_smul]; exact col_fix fun j => (column j).1⟩
      Twist.flip rotate
  | move _ ih =>
    exact extend T ih .X ⟨1,one_ne_zero,by rw [one_smul]; exact col_fix fun j => (column j).2⟩
      Twist.short shear
  | diag u hu _ ih =>
    have a : T.aut u ≠ 0 := by simpa using hu
    have b := mul_ne_zero (pow_ne_zero 2 hu) (pow_ne_zero 2 a)
    exact extend T ih (.D _ _ _ (inv_ne_zero hu) one_ne_zero b)
      (diagonal_fix T _ _ _ (inv_ne_zero hu) one_ne_zero b) _ (dilate T u hu)
  | scale s hs _ ih =>
    exact extend T ih (.D _ _ _ one_ne_zero one_ne_zero hs)
      (diagonal_fix T _ _ _ one_ne_zero one_ne_zero hs) _ (rescale T s)

theorem all_planes (d : Direction K) :
    ∃ g : ambient T, g • axes K 1 = axes K 1 ∧ g • axes K 2 = pencil T d := by
  obtain ⟨g,hg,h⟩ := lift T (T.every_ray d)
  exact ⟨g,hg,plane_eq T g hg d one_ne_zero (by rw [one_smul,h])⟩

/-- Exact fiber of the diagonal orbit at the standard one-space. -/
theorem closed (L : Set (Space K)) :
    (L,axes K 1) ∈ MulAction.orbit (ambient T) (axes K 2,axes K 1) ↔
      ∃ d, L = pencil T d := by
  rw [MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨g,hg⟩
    have e : g • axes K 2 = L := congrArg Prod.fst hg
    rw [← e]
    exact no_extra T g (congrArg Prod.snd hg)
  · rintro ⟨d,rfl⟩
    obtain ⟨g,a,b⟩ := all_planes T d
    exact ⟨g,Prod.ext b a⟩

theorem binary_closed (i : ℕ) (L : Set (Space (Binary i))) :
    (L,axes (Binary i) 1) ∈ MulAction.orbit (ambient (twist i))
      (axes (Binary i) 2,axes (Binary i) 1) ↔ ∃ d, L = pencil (twist i) d :=
  closed (twist i) L

end PartialEFT.Suzuki.Return
