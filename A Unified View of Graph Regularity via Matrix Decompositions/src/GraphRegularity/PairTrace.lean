import GraphRegularity.Tail
noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace GraphRegularity.Cube
variable {k m : ℕ}

def feat (x : V k) : Vec (Idx k) := WithLp.toLp 2 fun i => pair i x
def code (w : V k → ℝ) := ∑ y, w y • feat y
def space (B : Mat (V k)) :=
  Submodule.span ℝ (Set.range fun x => code (fun y => B (x,y)))

theorem dim_le (H : Mat (V k)) (d : V k → ℝ) (hs : Positive.SignedExpansion H (Fin m)) :
    Module.finrank ℝ (space (full d H)) ≤ m := by
  obtain ⟨C,w,he⟩ := hs
  let a (i : Fin m) (x : V k) := if (C i).1 x then d x * w i else 0
  let v (i : Fin m) (y : V k) := if (C i).2 y then d y else 0
  let W := Submodule.span ℝ (Set.range fun i => code (v i))
  apply le_trans _ (show Module.finrank ℝ W ≤ m by
    simpa [W,Set.finrank] using (finrank_range_le_card (R := ℝ) fun i => code (v i)))
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨x,rfl⟩
  rw [SetLike.mem_coe,Submodule.mem_span_range_iff_exists_fun]
  refine ⟨fun i => a i x,?_⟩
  simp only [code,smul_sum,smul_smul,full,he,Positive.gate,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [sum_smul]
  apply sum_congr rfl
  intro i _
  cases h : (C i).1 x <;> cases g : (C i).2 y <;>
    simp [a,v,h,g,inside]
  ring_nf

def dot (x y : V k) := ∑ i, bit i x * bit i y

theorem feat_dot (x y : V k) : ⟪feat x,feat y⟫ = dot x y ^ 2 - k := by
  rw [PiLp.inner_apply,Fintype.sum_prod_type,dot,sq,sum_mul]
  have hh (i j : Fin k) : ⟪feat x (i,j),feat y (i,j)⟫ =
      bit i x * bit i y * (bit j x * bit j y) - (if i = j then 1 else 0) := by
    by_cases h : i = j
    · subst j
      simp [feat,pair,← sq,mul_pow,bit_sq]
    simp [feat,pair,h]
    ring_nf
  simp only [hh,sum_sub_distrib,sum_ite_eq,mem_univ,ite_true,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one,mul_sum]

def trace (B : Mat (V k)) := ∑ p : V k × V k, B p * (dot p.1 p.2 ^ 2 - k)

theorem row_trace (B : Mat (V k)) (x : V k)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ (space B))) ℝ (space B)) :
    ∑ y, B (x,y) * (dot x y ^ 2 - k) =
    ∑ j, ∑ y, B (x,y) * test (b j : Vec (Idx k)) x * test (b j : Vec (Idx k)) y := by
  let z : space B := ⟨code (fun y => B (x,y)),Submodule.subset_span ⟨x,rfl⟩⟩
  have h := b.sum_inner_mul_inner ((space B).orthogonalProjectionOnto (feat x)) z
  simp_rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right] at h
  have ht (u : Vec (Idx k)) (y) : ⟪feat y,u⟫ = test u y := by
    simp [PiLp.inner_apply,feat,test]
  have hz (j) : ⟪b j,z⟫ = ∑ y, B (x,y) * test (b j : Vec (Idx k)) y := by
    change ⟪(b j : Vec (Idx k)),code (fun y => B (x,y))⟫ = _
    rw [real_inner_comm,code,sum_inner]
    simp only [real_inner_smul_left,ht]
  have hx : ⟪feat x,(z : Vec (Idx k))⟫ = ∑ y, B (x,y) * (dot x y ^ 2 - k) := by
    change ⟪feat x,code (fun y => B (x,y))⟫ = _
    rw [code,inner_sum]
    simp only [real_inner_smul_right,feat_dot]
  rw [← hx,← h]
  apply sum_congr rfl
  intro j _
  rw [ht,hz,mul_sum]
  apply sum_congr rfl
  intro y _
  ring_nf

theorem trace_bound {B : Mat (V k)} {h U : ℝ}
    (hu : ∀ b : Vec (Idx k), ‖b‖ = 1 → form B (test b) * h ≤ U) :
    trace B * h ≤ Module.finrank ℝ (space B) * U := by
  let b := stdOrthonormalBasis ℝ (space B)
  rw [trace,Fintype.sum_prod_type]
  simp_rw [fun x => row_trace B x b]
  rw [sum_comm,sum_mul]
  have he := sum_le_sum (s := univ) fun j _ => hu (b j : Vec (Idx k)) (b.orthonormal.1 j)
  simpa only [form,bil,Fintype.sum_prod_type,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using he

end GraphRegularity.Cube
