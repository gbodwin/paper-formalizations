import VeryFaulty.Scope
namespace VeryFaulty.Unit
open Finset Sum
variable {f β a b C n p q : ℕ}

/-- The outer quantifier is over every preserving subgraph. -/
def Lower (A : Block) (f β a b C : ℕ) :=
  Clean A.E ∧ A.s ≠ A.t ∧ ∀ H, FT A.E H one {(A.s,A.t)} f β →
    (Fintype.card A.V)^a ≤ C^a * H.card^b

theorem restrict_pad (A : Block) (m : ℕ) {H : Edges (A.V ⊕ Fin m)}
    (h : FT (join A.E (∅ : Edges (Fin m)) ∅) H one {(inl A.s,inl A.t)} f β) :
    FT A.E (restrict (left (Fin m)) H A.E) one {(A.s,A.t)} f β := by
  refine ⟨filter_subset _ _,?_⟩
  intro F sub hc s t ht d u
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (mem_singleton.mp ht)
  obtain ⟨r,pr,rd⟩ := u
  let D : Edges (Fin m) := ∅
  have ft : fail F D ⊆ join A.E ∅ ∅ := fail_sub sub (empty_subset _)
  have card : (fail F D).card ≤ f := fail_card.trans (by simpa [D])
  have path : Walk (join A.E ∅ ∅ \ fail F D) one (inl A.s) (inl A.t) r :=
    walk_map pr inl (fun x y e => by simpa only [mem_sdiff,jl,fl] using e)
  obtain ⟨l,p',le⟩ := h.2 ft card (mem_singleton_self _) ⟨r,path,rd⟩
  refine ⟨l,?_,le⟩
  apply walk_map p' (Sum.elim id (fun _ => A.s))
  rintro (x|x) (y|y) hxy <;> obtain ⟨e,g⟩ := mem_sdiff.mp hxy
  · exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨jl.mp (h.1 e),e⟩,mt fl.mpr g⟩
  · exact (notMem_empty _ (jc.mp (h.1 e))).elim
  · exact (jn (h.1 e)).elim
  · exact (notMem_empty _ (jr.mp (h.1 e))).elim

theorem lower_pad {A : Block} (ha : Lower A f β a b C)
    (lo : Fintype.card A.V ≤ n) (hi : n ≤ 2*Fintype.card A.V*C) :
    ∃ B : Block, Fintype.card B.V = n ∧ Lower B f β a b (2*C*C) := by
  let m := n-Fintype.card A.V
  have card : Fintype.card (pad A m).V = n := by
    change Fintype.card (A.V ⊕ Fin m) = _
    rw [Fintype.card_sum,Fintype.card_fin]; unfold m; omega
  refine ⟨pad A m,card,clean_join ha.1 (fun _ _ h => (notMem_empty _ h).elim),
    fun h => ha.2.1 (inl.inj h),?_⟩
  intro H h
  change Edges (A.V ⊕ Fin m) at H
  have r := ha.2.2 _ (restrict_pad A m h)
  have bound := r.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (restrict_card (f := left (Fin m)) inl_injective) _))
  rw [card]
  calc
    _ ≤ (2*C*Fintype.card A.V)^a := Nat.pow_le_pow_left (by rwa [mul_right_comm]) _
    _ ≤ (2*C)^a*(C^a*H.card^b) := by rw [mul_pow]; exact Nat.mul_le_mul_left _ bound
    _ = _ := by rw [mul_pow (2*C),mul_assoc]; rfl

structure Input where
  V : Type
  [fv : Fintype V]
  [de : DecidableEq V]
  d : ℕ
  e : ℕ
  hd : 0 < d
  he : 0 < e
  X : Fin d → V
  Y : Fin e → V
  E : Edges V
  l : ℕ
attribute [instance] Input.fv Input.de

def Premise34 (p C n : ℕ) : Prop :=
  ∃ Z : Input, Fintype.card Z.V = n ∧ Forced Z.E Z.X Z.Y Z.l ∧
    n^(11*p-1) ≤ Z.E.card^(10*p) ∧ 4*Z.d^2 ≤ C*n ∧ 4*Z.e^2 ≤ C*n

def Premise35 (p q C n : ℕ) : Prop :=
  ∃ (Z : Input) (g k β : ℕ), Fintype.card Z.V = n ∧ Inner Z.E Z.X Z.Y Z.l g k ∧
    β < g ∧ n^(p+1) ≤ k^p ∧ n ≤ β^q ∧ (g+3)*Z.d^2 ≤ C*n ∧ (g+3)*Z.e^2 ≤ C*n

theorem budget {N C t : ℕ} (hc : 0 < C) (h : C*(t+1) ≤ N) :
    t ≤ N/C ∧ C*(N/C) ≤ N ∧ N ≤ 2*(N/C)*C := by
  have lower := (Nat.le_div_iff_mul_le hc).mpr (by rwa [mul_comm] : (t+1)*C ≤ N)
  have b := Nat.div_add_mod N C
  have r := Nat.mod_lt N hc
  have hm : C ≤ C*(N/C) := Nat.le_mul_of_pos_right _ (by omega)
  rw [mul_assoc,mul_comm (N/C)]
  omega

/-- All sufficiently large sizes, under an all-sufficiently-large input.
The threshold may depend on p, as appropriate for a vanishing exponent loss. -/
theorem family34 (hp : 0 < p) {t : ℕ} (input : ∀ n ≥ t, Premise34 p C n)
    (N : ℕ) (hn : factor C*(t+1) ≤ N) :
    ∃ A : Block, Fintype.card A.V = N ∧ Lower A 2 0 (11*p-1) (10*p) (2*factor C*factor C) := by
  obtain ⟨lo,hi,hsize⟩ := budget (by unfold factor; omega) hn
  obtain ⟨Z,hv,h,hk,hs,ht⟩ := input _ lo
  rw [← hv] at hi hsize hk hs ht
  obtain ⟨A,a,b,c,u,l⟩ := rate34 h p hp hk Z.hd Z.he (by simp) (by simp) hs ht
  exact lower_pad (A := A) (C := factor C) ⟨c,u,l⟩ (b.trans hi)
    (hsize.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ a)))

/-- A fixed polynomial stretch and superlinear size at each large
vertex count provided the input family has the corresponding coverage. -/
theorem family35 (_hp : 0 < p) (_hq : 0 < q) {t : ℕ} (input : ∀ n ≥ t, Premise35 p q C n)
    (N : ℕ) (hn : factor C*(t+1) ≤ N) :
    ∃ (A : Block) (β : ℕ), Fintype.card A.V = N ∧ N ≤ 2*factor C*β^q ∧
      Lower A 2 β (p+1) p (2*factor C*factor C) := by
  obtain ⟨lo,hi,hsize⟩ := budget (by unfold factor; omega) hn
  obtain ⟨Z,g,k,β,hv,h,hg,hk,hb,hs,ht⟩ := input _ lo
  rw [← hv] at hi hsize hk hb hs ht
  obtain ⟨A,a,b,c,u,l⟩ := theorem35_transfer h hg Z.d Z.e Z.hd Z.he (by simp) (by simp)
  have sz := b.trans (two_size Z.hd Z.he hs ht)
  have w : Lower A 2 β (p+1) p (factor C) :=
    ⟨c,u,fun H hft => rate sz (hk.trans (Nat.pow_le_pow_left (l H hft) _))⟩
  obtain ⟨D,card,hard⟩ := lower_pad w (sz.trans hi)
    (hsize.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ a)))
  refine ⟨D,β,card,hsize.trans ?_,hard⟩
  rw [mul_right_comm]
  exact Nat.mul_le_mul_left _ hb

/-- For a sparse sequence of input sizes, no interpolation hypothesis is
needed to obtain arbitrarily large instances. -/
theorem unbounded35 (hp : 0 < p) (hq : 0 < q)
    (input : ∀ t, ∃ n ≥ t, Premise35 p q C n) :
    ∀ t, ∃ (A : Block) (β : ℕ), t ≤ Fintype.card A.V ∧
      Fintype.card A.V ≤ factor C*β^q ∧ Lower A 2 β (p+1) p (factor C) := by
  intro t
  obtain ⟨n,hn,Z,g,k,β,hv,h,hg,hk,hb,hs,ht⟩ := input t
  rw [← hv] at hn hk hb hs ht
  obtain ⟨A,lo,hi,hc,hd,hbound⟩ := rate35 h hg p q hp hq hk hb Z.hd Z.he (by simp) (by simp) hs ht
  exact ⟨A,β,hn.trans lo,hi,hc,hd,hbound⟩

end VeryFaulty.Unit
