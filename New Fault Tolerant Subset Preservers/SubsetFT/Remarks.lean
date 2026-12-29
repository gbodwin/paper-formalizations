import SubsetFT.Conditional
namespace SubsetFT.Remarks
open Rect Attach
variable {n m g σ C : Nat}

/-- ICALP L165–166. An incoming shortest tree for each target suffices. -/
theorem targetCap {dir : Bool} (F : Box n g) (hard : F.forces dir m) :
    m ≤ F.T.length * n := by
  have each : ∀ t, ∃ l : Edges n, l.length ≤ n ∧
      ∃ R, InTree F.G R (unit n) t ∧ ∀ x y, R x y → (x,y) ∈ l := by
    intro t
    obtain ⟨p,r⟩ := makeReverse (positive F.G) t
    refine ⟨(List.finRange n).map (fun v => (v,p v)),by simp,_,r,?_⟩
    rintro x y ⟨_,rfl⟩
    exact List.mem_map.mpr ⟨x,List.mem_finRange _,rfl⟩
  obtain ⟨L,len,mem⟩ := bundle F.T (fun t l => ∃ R, InTree F.G R (unit n) t ∧
    ∀ x y, R x y → (x,y) ∈ l) n each
  refine Nat.le_trans (hard (keep F.G L) (fun _ _ e => e.1) ?_ L
    (fun _ _ e => .inl e.2)) len
  intro s hs t ht
  obtain ⟨_,sub,R,tree,inc⟩ := mem t ht
  exact ⟨_,(tree.2 (F.opt s hs t ht)).mono (fun _ _ e => ⟨tree.1 e,sub (inc _ _ e)⟩),
    Nat.le_refl _⟩

theorem necessary (F : Box n g) (hard : F.forces false m) (pn : 0 < n) (ps : 0 < σ)
    (large : n*σ ≤ C*m) (cap : F.T.length^2*(g+1) ≤ n*σ) :
    σ ≤ C*F.T.length ∧ σ*(g+1) ≤ C^2*n := by
  have h := Nat.le_trans large (Nat.mul_le_mul_left C (targetCap F hard))
  rw [← Nat.mul_assoc, Nat.mul_comm _ n] at h
  have k := Nat.le_of_mul_le_mul_left h pn
  refine ⟨k,Nat.le_of_mul_le_mul_right (c := σ) ?_ ps⟩
  rw [Nat.mul_right_comm σ,← Nat.pow_two,Nat.mul_assoc (C^2)]
  apply Nat.le_trans (Nat.mul_le_mul_right (g+1) (Nat.pow_le_pow_left k 2))
  rw [Nat.mul_pow,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ cap

/-- L217–221. The statement allows the other parameters to grow when
the required edge count still dominates the size after the reduction. -/
def Superlinear :=
  ∀ K b : Nat, ∃ N, b ≤ N ∧ ∃ (G : Rel N) (s t : Fin N), s ≠ t ∧
    ∀ H, Preserves G H (unit N) (onePair s t) (single true true) →
      ∀ E, Covers true H E → K*N < E.length

theorem trade (hyp : ∀ K b : Nat, ∃ n k g m, ∃ F : Box n g,
    b ≤ n ∧ F.S.length ≤ k ∧ F.T.length ≤ k ∧ g ≤ k ∧
    K*(n+21*k^3) < m ∧ F.forces true m) : Superlinear := by
  intro K b
  obtain ⟨n,k,g,m,F,lb,hs,ht,hg,big,f⟩ := hyp K b
  obtain ⟨I,force⟩ := F.square hs ht hg f
  obtain ⟨N,lo,hi,G,s,t,pr⟩ := I.theorem39 force
  have greater := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left K hi) big
  refine ⟨N,Nat.le_trans lb lo,G,s,t,?_,fun H ok E cov =>
    Nat.lt_of_lt_of_le greater (pr H ok E cov)⟩
  intro eq
  subst t
  have h : Preserves G (fun _ _ => False) (unit N) (onePair s s) (single true true) := by
    apply preserves_of_route (fun _ _ e => False.elim e)
    rintro f _ a b ⟨rfl,rfl⟩ d _
    exact ⟨0,.nil,Nat.zero_le _⟩
  have zero := pr _ h [] (fun _ _ e => False.elim e)
  simp at zero
  omega

/-- Power form of the example exponent 1.01. Only arbitrarily large
hard instances are needed, with the constants fixed along that family. -/
theorem weak101 {C D : Nat} (hyp : ∀ b : Nat, ∃ n k g m, ∃ F : Box n g,
    b ≤ n ∧ F.S.length ≤ k ∧ F.T.length ≤ k ∧ g ≤ k ∧
    k^3 ≤ C*n ∧ n^101 ≤ D*m^100 ∧ F.forces true m) : Superlinear := by
  apply trade
  intro K b
  let M := K*(1+21*C)
  obtain ⟨n,k,g,m,F,lb,s,t,h,c,d,f⟩ := hyp (b+D*M^100+1)
  refine ⟨n,k,g,m,F,by omega,s,t,h,?_,f⟩
  have hi : n+21*k^3 ≤ (1+21*C)*n := by
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
    omega
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left K hi)
  rw [← Nat.mul_assoc]
  apply Nat.lt_of_not_le
  intro le
  have u := Nat.le_trans d (Nat.mul_le_mul_left D (Nat.pow_le_pow_left le 100))
  change n^(100+1) ≤ D*(M*n)^100 at u
  rw [Nat.pow_succ, Nat.mul_comm (n^100), Nat.mul_pow,← Nat.mul_assoc] at u
  have := Nat.le_of_mul_le_mul_right u (Nat.pow_pos (show 0 < n by omega))
  omega

end SubsetFT.Remarks

namespace SubsetFT.Remarks
open Attach Transfer
/-- L1068–1070. The hardness density also gives the lower bound on k.
The two inequalities are the cubed form of the claimed spine scale. -/
theorem spineScale {n g k m C D : Nat} (F : Box n g) (pn : 0 < n)
    (hard : F.forces true m) (size : F.T.length ≤ k) (small : k^3 ≤ C*n)
    (density : n^4 ≤ D*m^3) :
    n ≤ D*k^3 ∧ 8*n^2 ≤ D^2*(Hard.last k)^3 ∧ (Hard.last k)^3 ≤ 8*C^2*n^2 := by
  have l := Nat.le_trans (targetCap F hard) (Nat.mul_le_mul_right n size)
  have h := Nat.le_trans density (Nat.mul_le_mul_left D (Nat.pow_le_pow_left l 3))
  rw [Nat.pow_succ n 3,Nat.mul_comm (n^3),Nat.mul_pow,← Nat.mul_assoc] at h
  have low := Nat.le_of_mul_le_mul_right h (Nat.pow_pos pn)
  have eq : (Hard.last k)^3 = 8*(k^3)^2 := by
    rw [Hard.last,Nat.mul_pow,Nat.mul_pow, Nat.pow_two (k^3)]
  rw [eq,Nat.mul_left_comm (D^2) 8,Nat.mul_assoc 8,← Nat.mul_pow,← Nat.mul_pow]
  exact ⟨low,Nat.mul_le_mul_left _ (Nat.pow_le_pow_left low _),
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left small _)⟩
end SubsetFT.Remarks
