import PartialEFT.Octagon
import Mathlib.Data.Nat.Sqrt

namespace PartialEFT.Incidence
open Finset Graph
variable {L R E : Type} [Fintype L] [Fintype R] [Fintype E]
  {q c f a : ℕ}

/-- The only incidence-geometry input. Bounds needed from B.2 at scale q,
retaining only the directions used below. -/
structure Data (I : Incidence L R E) (q c : ℕ) : Prop where
  points : q^11 ≤ Fintype.card L
  points' : Fintype.card L ≤ c*q^11
  lines : Fintype.card R ≤ c*q^10
  degree : ∀ x : L, ∃ S : Finset E, q ≤ S.card ∧ ∀ e ∈ S, I.point e = x
  polygons : ∀ j, 2 ≤ j → j ≤ 7 → ¬I.Polygon j

theorem corollaryB3 {I : Incidence L R E} (h : I.Data q c) :
    I.Girth16 ∧ q^12 ≤ Fintype.card E := by
  classical
  refine ⟨I.corollaryB3_girth h.polygons, ?_⟩
  calc
    q^12 = q^11*q := by ring
    _ ≤ Fintype.card L*q := Nat.mul_le_mul_right _ h.points
    _ = ∑ _x : L, q := by simp
    _ ≤ ∑ x : L, (univ.filter (fun e => I.point e = x)).card := by
      apply sum_le_sum
      intro x _
      obtain ⟨S,b,p⟩ := h.degree x
      exact b.trans (card_le_card fun e he => mem_filter.mpr ⟨mem_univ _,p e he⟩)
    _ = Fintype.card E := by rw [sum_card_fiberwise_eq_card_filter univ univ I.point]; simp

theorem rounded (hq : 0 < q) (hf : q ≤ f) :
    ∃ a : ℕ, 0 < a ∧ a*(q*a) ≤ f ∧ f ≤ 4*q*a^2 := by
  let a := Nat.sqrt (f/q)
  have pos : 1 ≤ a := Nat.le_sqrt.mpr ((Nat.le_div_iff_mul_le hq).mpr (by simpa using hf))
  refine ⟨a,pos,?_,?_⟩
  · have := (Nat.le_div_iff_mul_le hq).mp (Nat.sqrt_le (f/q))
    unfold a
    nlinarith
  · have l : f < (a+1)*(a+1)*q := (Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_sqrt _)
    have m : a+1 ≤ 2*a := by omega
    exact l.le.trans ((Nat.mul_le_mul_right q (Nat.mul_le_mul m m)).trans (by ring_nf; omega))

def Lower (V E : Type) [Fintype V] [Fintype E] [LinearOrder E] (G : Graph V E)
    (c f t : ℕ) :=
  t ≤ Fintype.card V ∧ Fintype.card V ≤ 2*c*f^11 ∧
  ∀ H : Finset E, G.EFT (fun _ => 1) univ H f 13 →
    H = univ ∧ f^3 * (Fintype.card V)^8 ≤ 4^3*(2*c)^8*H.card^7

theorem fixedCopies {I : Incidence L R E} (h : I.Data q c) (hq : 0 < q)
    (ha : 0 < a) (ab : a*(q*a) ≤ f) (fl : f ≤ 4*q*a^2) :
    letI := weightOrder (fun _ : Copy E a (q*a) => 1)
    Lower _ _ (I.lift a (q*a)).graph c f q := by
  let _ := weightOrder (fun _ : Copy E a (q*a) => 1)
  let N := Fintype.card ((L × Fin a) ⊕ (R × Fin (q*a)))
  have eq : N = Fintype.card L*a + Fintype.card R*(q*a) := by simp [N]
  have n : N ≤ 2*c*q^11*a := by
    rw [eq]
    apply (Nat.add_le_add (Nat.mul_le_mul_right a h.points')
      (Nat.mul_le_mul_right (q*a) h.lines)).trans
    exact le_of_eq (by ring)
  have lo : q ≤ N := by
    rw [eq]
    have u : q ≤ q^11 := by simpa using (Nat.pow_le_pow_right hq (by decide : 1 ≤ 11))
    exact le_add_right ((u.trans h.points).trans (Nat.le_mul_of_pos_right _ ha))
  have hi : N ≤ 2*c*f^11 := by
    apply n.trans
    rw [mul_assoc]
    apply Nat.mul_le_mul_left
    have ha' : a ≤ a^11 := by simpa using (Nat.pow_le_pow_right ha (by decide : 1 ≤ 11))
    apply (Nat.mul_le_mul_left _ ha').trans
    rw [← mul_pow]
    exact Nat.pow_le_pow_left ((Nat.le_mul_of_pos_left _ ha).trans ab) _
  refine ⟨lo,hi,?_⟩
  intro H eft
  obtain ⟨girth,edges⟩ := corollaryB3 h
  have forced' := I.forced girth ((Nat.sub_le _ 1).trans ab) (by decide : 13 ≤ 14) H eft
  refine ⟨forced',?_⟩
  have count : q^13*a^2 ≤ H.card := by
    rw [forced',card_univ]
    simp only [Copy,Fintype.card_prod,Fintype.card_fin]
    apply le_trans _ (Nat.mul_le_mul_right _ edges)
    exact le_of_eq (by ring)
  calc
    _ ≤ (4*q*a^2)^3*(2*c*q^11*a)^8 :=
      Nat.mul_le_mul (Nat.pow_le_pow_left fl _) (Nat.pow_le_pow_left n _)
    _ = 4^3*(2*c)^8*(q^13*a^2)^7 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left count _)

theorem theoremB1 {I : Incidence L R E} (h : I.Data q c) (hq : 0 < q) (hf : q ≤ f) :
    ∃ a : ℕ, 0 < a ∧ a*(q*a) ≤ f ∧
      letI := weightOrder (fun _ : Copy E a (q*a) => 1)
      Lower _ _ (I.lift a (q*a)).graph c f q := by
  obtain ⟨a,ha,ab,fl⟩ := rounded hq hf
  exact ⟨a,ha,ab,fixedCopies h hq ha ab fl⟩

/-- External premise B.2, as an explicit hypothesis. -/
def ReeTits (c : ℕ) : Prop :=
  ∀ t : ℕ, ∃ q : ℕ, t ≤ q ∧ 0 < q ∧ ∃ (L R E : Type) (_ : Fintype L)
    (_ : Fintype R) (_ : Fintype E) (I : Incidence L R E), I.Data q c

theorem theorem21 (rt : ReeTits c) (t : ℕ) :
    ∃ q, t ≤ q ∧ 0 < q ∧ ∀ f : ℕ, q ≤ f →
      ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : LinearOrder E)
        (G : Graph V E), Lower V E G c f t := by
  obtain ⟨q,tq,hq,L,R,E,il,ir,ie,I,h⟩ := rt t
  refine ⟨q,tq,hq,?_⟩
  intro f hf
  obtain ⟨a,_,_,l⟩ := theoremB1 h hq hf
  exact ⟨_,_,_,_,_,(I.lift a (q*a)).graph,tq.trans l.1,l.2⟩

end PartialEFT.Incidence
