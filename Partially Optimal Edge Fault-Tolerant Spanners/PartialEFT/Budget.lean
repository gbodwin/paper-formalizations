import PartialEFT.Joint

namespace PartialEFT.Incidence
open Finset Graph

/-- If the copies grow linearly and the capacity quadratically, choose the
last size before capacity first overtakes a prescribed monotone budget. -/
theorem crossing {F : ℕ → ℕ} (mono : Monotone F) {n q : ℕ} (hq : 0 < q)
    (start : q ≤ F n) (cap : ∀ a, 1 ≤ a → F (n*a) ≤ n*a) :
    ∃ a, 0 < a ∧ a*(q*a) ≤ F (n*a) ∧ F (n*a) ≤ 4*q*a^2 := by
  have stop : ∃ i : ℕ, F (n*(i+1)) < (i+1)*(q*(i+1)) := by
    refine ⟨n,(cap (n+1) (by omega)).trans_lt ?_⟩
    have := Nat.le_mul_of_pos_left (n+1) hq
    rw [mul_comm (n+1)]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  let a := Nat.find stop
  have ended : F (n*(a+1)) < (a+1)*(q*(a+1)) := Nat.find_spec stop
  have pos : 0 < a := by
    by_contra! h
    have eq : a = 0 := by omega
    simp [eq] at ended
    omega
  refine ⟨a,pos,?_,?_⟩
  · have z := Nat.find_min stop (show a-1 < Nat.find stop by change a-1 < a; omega)
    rw [Nat.sub_add_cancel pos] at z
    exact le_of_not_gt z
  · have twice : a+1 ≤ 2*a := by omega
    apply (mono (Nat.mul_le_mul_left n (Nat.le_succ a))).trans
    exact ended.le.trans ((Nat.mul_le_mul twice (Nat.mul_le_mul_left q twice)).trans
      (le_of_eq (by ring)))

variable {L R E : Type} [Fintype L] [Fintype R] {q c C : ℕ}

theorem smaller {I : Incidence L R E} (h : I.Data q c) (hc : 0 < C) (le : C ≤ q) :
    I.Data (q/C) (c*(2*C)^11) := by
  have small : q/C ≤ q := Nat.div_le_self _ _
  have big : q ≤ 2*C*(q/C) := by
    have a := Nat.mod_add_div q C
    have b := Nat.mod_lt q hc
    have d := Nat.le_mul_of_pos_right C (Nat.div_pos le hc)
    rw [mul_assoc]
    omega
  refine ⟨(Nat.pow_le_pow_left small _).trans h.points,?_,?_,?_,h.polygons⟩
  · rw [mul_assoc,← mul_pow]
    exact h.points'.trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left big 11))
  · apply h.lines.trans
    apply (Nat.mul_le_mul_left c (Nat.pow_le_pow_left big 10)).trans
    rw [mul_pow,← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by omega) (by decide)))
  · intro x
    obtain ⟨S,b,i⟩ := h.degree x
    exact ⟨S,small.trans b,i⟩

/-- A stronger reading with the budget fixed as a monotone function of the
actual number of output vertices. The growth assumptions need only hold
beyond N₀ and allow any fixed positive lower constant. -/
theorem prescribed (rt : ReeTits c) (F : ℕ → ℕ) (mono : Monotone F) (hc : 0 < C)
    (N₀ : ℕ) (growth : ∀ N, N₀ ≤ N → N ≤ (C*F N)^11 ∧ F N ≤ N) (t : ℕ) :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : LinearOrder E)
      (G : Graph V E), t ≤ Fintype.card V ∧
      ∀ H : Finset E, G.EFT (fun _ => 1) univ H (F (Fintype.card V)) 13 →
        H = univ ∧ (F (Fintype.card V))^3 * (Fintype.card V)^8 ≤
          4^3*(2*(c*(2*C)^11))^8 * H.card^7 ∧
          F (Fintype.card V)*Fintype.card V ≤ 6*H.card := by
  let T := max (max N₀ t) 2
  obtain ⟨q,b,hq,L,R,E,il,ir,ie,I,h⟩ := rt (C*T)
  have hT : 2 ≤ T := le_max_right _ _
  have le : C ≤ q := (Nat.le_mul_of_pos_right _ (by omega : 0 < T)).trans b
  let z := q/C
  have zpos : 0 < z := Nat.div_pos le hc
  have tz : T ≤ z := (Nat.le_div_iff_mul_le hc).mpr (by rwa [mul_comm])
  let n := Fintype.card L + Fintype.card R*z
  have nq : q^11 ≤ n := h.points.trans (Nat.le_add_right _ _)
  have n0 : N₀ ≤ n := by
    have a : q ≤ q^11 := by simpa using Nat.pow_le_pow_right hq (by decide : 1 ≤ 11)
    have d := Nat.div_le_self q C
    unfold T z at *
    omega
  have start : z ≤ F n := by
    have bound := nq.trans (growth _ n0).1
    have cmp : q ≤ C*F n := by
      by_contra! lt
      exact bound.not_gt (Nat.pow_lt_pow_left lt (by decide))
    have hdiv := Nat.mul_div_le q C
    exact Nat.le_of_mul_le_mul_left (hdiv.trans cmp) hc
  obtain ⟨a,ha,u,v⟩ := crossing mono zpos start (fun i hi =>
    (growth _ (n0.trans (Nat.le_mul_of_pos_right _ hi))).2)
  have old := fixedCopies (smaller h hc le) zpos ha u v
  let _ := weightOrder (fun _ : Copy E a (z*a) => 1)
  have low : Lower _ _ (I.lift a (z*a)).graph (c*(2*C)^11) (F (n*a)) T :=
    ⟨tz.trans old.1,old.2⟩
  obtain ⟨W,B,iw,ib,io,G,eq,result⟩ := selectExact hT low
  have num : Fintype.card W = n*a := by
    rw [eq]
    simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,n]
    ring
  have cap := (growth _ (n0.trans (Nat.le_mul_of_pos_right _ ha))).2
  refine ⟨W,B,iw,ib,io,G,((le_max_right N₀ t).trans (le_max_left _ _)).trans result.1,?_⟩
  intro H eft
  rw [num] at eft ⊢
  obtain ⟨u,b,w⟩ := result.2.2 H eft
  rw [num] at b w
  exact ⟨u,b,w cap⟩

end PartialEFT.Incidence
