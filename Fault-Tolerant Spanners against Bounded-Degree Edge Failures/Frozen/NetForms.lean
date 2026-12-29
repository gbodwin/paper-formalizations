prelude
import NetTrace
namespace Sharp
open LocalGraph JointCover TraceBound
variable {n : Nat}

def coeff (u v : Vec n) (e : E n) :=
  if e.1.val < e.2.val then u e.1*v e.2 + u e.2*v e.1 else (0 : Int)

theorem pairs (f : E n → Int) :
    Z (allPairs n) f = Z (vs n) (fun i => Z (vs n) fun j => f (i,j)) := by
  have h (l : List (V n)) :
      Z (l.flatMap fun i => (vs n).map (Prod.mk i)) f =
        Z l (fun i => Z (vs n) fun j => f (i,j)) := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.flatMap_cons,cons,← ih]
      simp [Z,List.map_append,List.sum_append,Function.comp_def]
  exact h (vs n)

theorem components (f : State n) (u v : Vec n) :
    form (Y f) u v = dot u v + sum (coeff u v) f := by
  let w := fun (i j : V n) => if i.val < j.val then coin f (i,j)*(u i*v j) else 0
  let w' := fun (i j : V n) => if i.val < j.val then coin f (i,j)*(u j*v i) else 0
  have hw (i j) : coin f (i,j)*coeff u v (i,j) = w i j + w' i j := by
    simp only [coeff,w,w'];split <;> simp [Int.mul_add]
  have h (i j : V n) : u i*(Y f i j*v j) =
      (if i = j then u i*v i else 0) + w i j + w' j i := by
    by_cases he : i = j
    · subst j;simp [Y,matrix,w,w']
    have hn : i.val ≠ j.val := fun t => he (Fin.ext t)
    have ne := Ne.symm he
    have e : Y f i j = coin f (key i j) := by
      have hh : (key i j).1 ≠ (key i j).2 := by
        rcases orient i j with h|h <;> rw [h] <;> first | exact he | exact ne
      simp [Y,matrix,he,coin,centered,entry,hh]
    rw [e]
    by_cases hl : i.val < j.val
    · simp [key,w,w',he,hl,show ¬j.val < i.val by omega,Nat.le_of_lt hl]
      grind
    · simp [key,w,w',he,hl,show j.val < i.val by omega,show ¬i.val ≤ j.val by omega]
      grind
  unfold form dot mv
  simp only [dot,← left,h,plus,sum,pairs,hw]
  have eq (i : V n) : Z (vs n) (fun j => if i = j then u i*v i else 0) = u i*v i :=
    TraceBound.diagonal (fun _ => u i*v i) i
  simp only [eq]
  rw [← swap (vs n) (vs n) w',Int.add_assoc]

theorem coeff_size (u v : Vec n) : size (coeff u v) ≤ 4*(wt u*wt v) := by
  have h (i j : V n) :
      sq (coeff u v (i,j)) ≤ 2*(sq (u i)*sq (v j)+sq (u j)*sq (v i)) := by
    unfold coeff; split
    · rw [← sq_mul,← sq_mul];exact triangle_sq _ _
    · simp [sq]
  unfold size allPairs
  rw [mjoin];simp only [Fabric.mapMass]
  apply Nat.le_trans (mono fun i _ => mono fun j _ => h i j)
  simp only [WalkMix.left,mplus,mscale]
  unfold wt
  exact Nat.le_of_eq (by rw [← Nat.two_mul,← Nat.mul_assoc])
theorem doubled (a b m : Nat) :
    (2*(a+b))^m ≤ 4^m*(a^m+b^m) := by
  by_cases h : a ≤ b
  · apply Nat.le_trans (Nat.pow_le_pow_left (by omega : 2*(a+b) ≤ 4*b) m)
    rw [Nat.mul_pow];exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  · apply Nat.le_trans (Nat.pow_le_pow_left (by omega : 2*(a+b) ≤ 4*a) m)
    rw [Nat.mul_pow];exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)

theorem forms {u v : Vec n} (hu : u ∈ net n) (hv : v ∈ net n) {m : Nat} (hm : 0 < m) :
    mass (samples n 3) (fun f => sq (form (Y f) u v)^m) ≤
    (samples n 3).length * (2^40*m*(n*n))^m := by
  let w := coeff u v
  let L := 144*m*(wt u*wt v)
  have h₁ : sq (dot u v) ≤ L := Nat.le_trans (cauchy _ _) (Nat.le_mul_of_pos_left _
    (Nat.mul_pos (by decide : 0 < 144) hm))
  have h₂ : 36*m*size w ≤ L := Nat.le_trans (Nat.mul_le_mul_left _ (coeff_size u v))
    (Nat.le_of_eq (by unfold L;rw [show 144=36*4 by decide];ac_rfl))
  have he (f : State n) : sq (form (Y f) u v)^m ≤
      4^m*(sq (dot u v)^m + (sum w f).natAbs^(2*m)) := by
    rw [components,Nat.pow_mul,Nat.pow_two]
    exact Nat.le_trans (Nat.pow_le_pow_left (triangle_sq _ _) m) (doubled _ _ _)
  apply Nat.le_trans (mono fun f _ => he f)
  rw [WalkMix.left,mplus,mconst]
  have h₃ := Nat.le_trans (scalar w m) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₂ m))
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₁ m)) h₃))
  rw [← Nat.two_mul,Nat.mul_left_comm 2 (samples _ _).length,Nat.mul_left_comm (4^m)]
  apply Nat.mul_le_mul_left
  have ht2 : 2 ≤ 2^m := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ m from hm)
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ht2))
  rw [← Nat.mul_pow,← Nat.mul_pow]
  apply Nat.pow_le_pow_left
  have ht := Nat.mul_le_mul (of_decide_eq_true (List.mem_filter.mp hu).2)
    (of_decide_eq_true (List.mem_filter.mp hv).2)
  apply Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left 2
    (Nat.mul_le_mul_left (144*m) ht)))
  have hg : 4*2*144*16384*16384 ≤ 2^40 := by decide
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl))
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hg))
end Sharp
