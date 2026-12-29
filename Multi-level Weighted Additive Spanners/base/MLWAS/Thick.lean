import MLWAS.Labels
namespace MLWAS.Repair
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {G : Graph V} {H F K : Edges V} {x y z : V}
  {S : Finset V} {d t i j a b k c N : ℕ} {D : Trip G}

def hits {E : Type} {I : Type} [Fintype I] (draw : I → E) (U : Finset E) :=
  (univ.filter fun i => draw i ∈ U).card

variable [Fintype V] {draw : Fin N → Sym2 V} {B : ℕ}

theorem pays_aux (m : Miss H D) {p : ℝ} (r : Paid G (toll H D) x y d p)
    (pre : Walk G G.E D.x x i) (endp : y = D.y) (bd : i+d ≤ limit D) :
    potential H D y (i+d) ≤ potential H D x i + p := by
  induction r generalizing i with
  | zero => simp
  | @more x y z l p e r ih =>
    have pr := pre.append (Walk.edge e)
    have suffix := paid_walk r
    subst z
    have u : Live D x i :=
      ⟨by omega,⟨_,le_rfl,pre⟩,⟨_,by omega,(Walk.cons e suffix).rev⟩⟩
    have v : Live D y (i+G.w s(x,y)) :=
      ⟨by omega,⟨_,le_rfl,pr⟩,⟨_,by omega,suffix.rev⟩⟩
    have h := rise m u v e rfl
    have l' := ih pr rfl (by omega)
    rw [← Nat.add_assoc]
    linarith

theorem pays (m : Miss H D) {p : ℝ} (r : Paid G (toll H D) D.x D.y d p)
    (bd : d ≤ limit D) : 1 ≤ p := by
  have q := pays_aux m r (.nil _) rfl (by omega)
  rwa [zero_add,atEnd m bd (paid_walk r),atStart,zero_add] at q

def Reliable (G : Graph V) (draw : Fin N → Sym2 V) (c B : ℕ) (H : Edges V) :=
  ∀ j < levels G, ∀ R : Finset (Label G), R.card ≤ B*width G*scale j →
    Disjoint (cut G R) H → levels G * c * hits draw (cut G R) < N * scale j

theorem fee_sum (H : Edges V) (D : Trip G) (draw : Fin N → Sym2 V) (j : ℕ) :
    ∑ i, band H D j (draw i) =
      (hits draw (cut G (labels H D (scale j))) : ℝ) / scale j := by
  unfold band hits
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one_div]
  congr 3
  ext
  simp

theorem thick (pl : Admissible G S c N draw) (good : Reliable G draw c B H)
    (m : Miss H D) (hx : D.x ∈ S) (hy : D.y ∈ S) :
    ∃ j < levels G, B * scale j ≤ (region H D (scale j)).card := by
  by_contra! thin
  obtain ⟨l,bd,p,le,r⟩ := pl.2.2.2 D hx hy _ (toll_pos H D)
  have pay := pays m r bd
  have dim : 0 < levels G := Nat.succ_pos _
  have small : ∀ j ∈ range (levels G),
      (levels G:ℝ)*c*(∑ i, band H D j (draw i)) < N := by
    intro j hj
    have val := thin j (mem_range.mp hj)
    have size := (label_size H D (scale j)).trans (Nat.mul_le_mul_right (width G) val.le)
    rw [mul_right_comm B] at size
    have h := good j (mem_range.mp hj) _ size (missed m _)
    rw [fee_sum,← mul_div_assoc, div_lt_iff₀ (by unfold scale; positivity)]
    exact_mod_cast h
  have fail := sum_lt_sum_of_nonempty (nonempty_range_iff.mpr dim.ne') small
  rw [← mul_sum,sum_comm,sum_const,card_range,nsmul_eq_mul] at fail
  have ge : (N:ℝ) ≤ c * ∑ i, toll H D (draw i) :=
    (le_mul_of_one_le_right (by positivity) pay).trans le
  have bad := mul_le_mul_of_nonneg_left ge (Nat.cast_nonneg (α := ℝ) (levels G))
  rw [← mul_assoc] at bad
  exact fail.not_ge bad

end
end MLWAS.Repair
