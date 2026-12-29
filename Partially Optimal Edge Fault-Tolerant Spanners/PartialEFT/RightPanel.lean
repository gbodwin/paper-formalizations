import PartialEFT.Actions
namespace PartialEFT.Suzuki.Return
open Wilson
open scoped Pointwise
variable {K : Type} [Field K] [CharP K 2] [Finite K] (T : Twist K)

def orbitPlane (x y : K) :=
  ∃ u : ambient T, Positive K true u ∧
    (u * reflect T true) • axes K 1 = axes K 1 ∧
    coordinates ((u * reflect T true) • unit K 1) = T.ray (some (x,y))

theorem push {b : Bool} {u t : ambient T}
    (h : Positive K b u) (ht : Sparse K t (rootEntry b)) : Positive K b (t*u) := by
  induction h with
  | one => simpa using (Positive.append Positive.one ht)
  | append _ k ih => rw [← mul_assoc]; exact .append ih k

theorem base_plane : orbitPlane T 0 0 := by
  refine ⟨1,.one,by rw [one_mul]; exact fixed T true,?_⟩
  rw [one_mul]
  change coordinates (move rho (unit K 1)) = _
  rw [rotate]
  simp [unit,coordinates,Twist.flip,Twist.ray,Twist.norm]

theorem plus_plane {x y : K} (h : orbitPlane T x y) : orbitPlane T (x+1) (y+x) := by
  obtain ⟨u,p,hg,e⟩ := h
  have a : op T .X • axes K 1 = axes K 1 :=
    fixed_one T _ one_ne_zero (by rw [one_smul]; exact col_fix fun j => (column j).2)
  refine ⟨op T .X*u,push T p (short_sparse T),by rw [mul_assoc,mul_smul,hg,a],?_⟩
  rw [mul_assoc,mul_smul]
  change coordinates (move short _) = _
  rw [shear,e]
  simp [Twist.short,Twist.ray,T.shift_norm]

theorem scale_plane (a : K) (ha : a ≠ 0) {x y : K} (h : orbitPlane T x y) :
    orbitPlane T (a*x) (a*T.aut a*y) := by
  obtain ⟨u,p,hg,e⟩ := h
  have nz : T.aut a ≠ 0 := by simpa using ha
  let t := a*T.aut a
  have nt := mul_ne_zero ha nz
  have nt' : T.aut t ≠ 0 := by simpa using (show t ≠ 0 from nt)
  have ns := mul_ne_zero (pow_ne_zero 2 nt) (pow_ne_zero 2 nt')
  let m : Generator K := .D _ _ _ (inv_ne_zero nt) one_ne_zero ns
  obtain ⟨k,hk,f⟩ := diagonal_fix T _ _ _ (inv_ne_zero nt) one_ne_zero ns
  have b := fixed_one T (op T m) hk f
  refine ⟨op T m*u,push T p (diag_sparse T true _ _ _),by rw [mul_assoc,mul_smul,hg,b],?_⟩
  rw [mul_assoc,mul_smul]
  change coordinates (diagonal T t⁻¹ 1 (t^2*T.aut t^2) _) = _
  have eq : T.aut t/t = a := by unfold t; rw [map_mul,T.twice]; field_simp
  rw [dilate T t nt,e,T.torus_ray _ _ _ nt,eq]

theorem translate_plane (a : K) {x y : K} (h : orbitPlane T x y) :
    orbitPlane T (x+a) (y+T.aut a*x) := by
  by_cases ha : a=0
  · simpa [ha] using h
  have nz : T.aut a ≠ 0 := by simpa using ha
  have r := scale_plane T a ha (plus_plane T (scale_plane T a⁻¹ (inv_ne_zero ha) h))
  rw [mul_add a, mul_inv_cancel_left₀ ha,mul_one,mul_add,map_inv₀,
      show a*T.aut a*(a⁻¹*(T.aut a)⁻¹*y) = y by field_simp,
      show a*T.aut a*(a⁻¹*x) = T.aut a*x by field_simp] at r
  exact r

theorem every_plane (x y : K) : orbitPlane T x y := by
  have h := base_plane T
  have vert : orbitPlane T 0 y := by
    by_cases hy : y=0
    · exact hy ▸ h
    let a := T.aut y/y
    have p : T.aut a*a = y := (mul_comm _ _).trans (T.dial y hy).1
    simpa only [zero_add,mul_zero,CharTwo.add_self_eq_zero,p] using
      translate_plane T a (translate_plane T a h)
  simpa using translate_plane T x vert

theorem right_factor (g : ambient T) (hg : g • axes K 1 = axes K 1) :
    g • axes K 2 = axes K 2 ∨
    ∃ u : ambient T, Positive K true u ∧ g • axes K 2 = u • reflect T true • axes K 2 := by
  obtain ⟨d,hd⟩ := no_extra T g hg
  rw [hd]
  rcases d with _|⟨x,y⟩
  · left
    have e := plane_eq T 1 (one_smul _ _) none one_ne_zero (by
      rw [one_smul,one_smul]; simp [coordinates,unit,Twist.ray])
    exact e.symm.trans (one_smul _ _)
  · obtain ⟨u,p,h,e⟩ := every_plane T x y
    exact .inr ⟨u,p,by rw [← mul_smul]; exact
      (plane_eq T _ h _ one_ne_zero (by rw [one_smul,e])).symm⟩
end PartialEFT.Suzuki.Return
