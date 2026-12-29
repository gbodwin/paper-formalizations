import MLWAS.Stitch
namespace MLWAS
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {G : Graph V} {H F K : Edges V} {x y z : V} {A : Family V}
  {C U S : Finset V} {d t : ℕ}


theorem bill_bound {m p n : ℕ} (ht : 0 < t) (hw : 1 ≤ G.W)
    (count : A.card*t ≤ n) (hp : p ≤ t^4) (h : t^2*m ≤ cap G A p) :
    m ≤ 12*n*G.W*t := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < t^2 by positivity)
  rw [Nat.mul_comm m]
  apply h.trans
  unfold cap
  calc
    _ ≤ t^4*(12*G.W)*A.card :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul hp (by omega))
    _ = 12*(A.card*t)*G.W*t*t^2 := by ring
    _ ≤ _ := by gcongr

theorem fourth {p : ℕ} (hp : 0 < p) :
    let t := ⌈Real.sqrt (Real.sqrt p)⌉₊
    0 < t ∧ p ≤ t^4 ∧ (t:ℝ) ≤ 2*Real.sqrt (Real.sqrt p) := by
  let r := Real.sqrt (Real.sqrt p)
  have one : 1 ≤ r := Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr (by exact_mod_cast hp))
  have pos := zero_lt_one.trans_le one
  refine ⟨Nat.ceil_pos.mpr pos,?_,(Nat.ceil_lt_add_one pos.le).le.trans (by change r+1 ≤ 2*r; linarith)⟩
  have e : r^4 = (p:ℝ) := by
    unfold r
    rw [show 4 = 2*2 by decide,pow_mul,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  have l : (p:ℝ) ≤ (↑⌈r⌉₊ : ℝ)^4 := e.ge.trans (by gcongr; exact Nat.le_ceil _)
  exact_mod_cast l

variable [Fintype V]

theorem trips {ι : Type} (I : Finset ι) (D : ι → Trip G)
    (ht : 0 < t) (hw : 1 ≤ G.W) (hp : I.card ≤ t^4) :
    ∃ K ⊆ G.E, (∀ i ∈ I, ∃ j, Walk G K (D i).x (D i).y j ∧ j ≤ (D i).len+6*G.W) ∧
      (K.card:ℝ) ≤ 75 * Fintype.card V * G.W * t := by
  obtain ⟨A,H,p⟩ := cluster G univ ht
  obtain ⟨K,sub,stretch,a,b,ha,hb,hk⟩ := two_sided I D p (t^2)
  obtain ⟨count,seed⟩ := p.count
  rw [card_univ] at count seed
  have ca := bill_bound ht hw count hp ha
  have cb := bill_bound ht hw count hp hb
  let n := Fintype.card V
  have base : H.card ≤ 3*n*G.W*t := by
    apply seed.trans
    change n*t + n*(t+1) ≤ _
    calc
      _ ≤ n*t + n*(t+t) := Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
      _ = 3*n*1*t := by ring
      _ ≤ _ := by gcongr
  have root : Real.sqrt (2*(↑(t^2):ℝ)) ≤ 2*(t:ℝ) := by
    have e := Real.sq_sqrt (show 0 ≤ 2*(↑(t^2):ℝ) by positivity)
    push_cast at *
    nlinarith [Real.sqrt_nonneg (2*(t:ℝ)^2)]
  refine ⟨K,sub,stretch,hk.trans ?_⟩
  have a' : (a:ℝ) ≤ 12 * (Fintype.card V:ℝ) * G.W * t := by exact_mod_cast ca
  have b' : (b:ℝ) ≤ 12 * (Fintype.card V:ℝ) * G.W * t := by exact_mod_cast cb
  have h' : (H.card:ℝ) ≤ 3 * (Fintype.card V:ℝ) * G.W * t := by exact_mod_cast base
  have r := mul_le_mul_of_nonneg_left root (show 0 ≤ 24*(Fintype.card V:ℝ)*G.W by positivity)
  linarith

def demandsReach (G : Graph V) (P : Finset (V × V)) :=
  P.filter (fun e => ∃ d, Walk G G.E e.1 e.2 d)

def demandTrip (G : Graph V) (P : Finset (V × V)) (e : {e // e ∈ demandsReach G P}) : Trip G :=
  let h := (mem_filter.mp e.property).2
  ⟨e.val.1,e.val.2,Nat.find h,Nat.find_spec h,fun _ p => Nat.find_min' h p⟩

/-- A deterministic variant of Corollary 2, including disconnected graphs and
    arbitrary finite ordered demands. No sampling or slack hypothesis. -/
theorem corollary_two (G : Graph V) (P : Finset (V × V)) :
    ∃ K ⊆ G.E, (∀ e ∈ P, Covers G K (6*G.W) e.1 e.2) ∧
      (K.card:ℝ) ≤ 150 * Fintype.card V * G.W * Real.sqrt (Real.sqrt P.card) := by
  by_cases hw : 1 ≤ G.W
  · rcases P.eq_empty_or_nonempty with e|ne
    · subst P
      exact ⟨∅,empty_subset _,by simp⟩
    obtain ⟨ht,hp,ub⟩ := fourth (card_pos.mpr ne)
    have le : (demandsReach G P).attach.card ≤ P.card := by
      rw [card_attach]
      exact card_filter_le ..
    obtain ⟨K,hK,r,c⟩ := trips _ (demandTrip G P) ht hw (le.trans hp)
    refine ⟨K,hK,?_,c.trans ?_⟩
    · intro e he d w
      let i : {e // e ∈ demandsReach G P} := ⟨e,mem_filter.mpr ⟨he,d,w⟩⟩
      obtain ⟨j,s,l⟩ := r i (mem_attach ..)
      exact ⟨j,s,l.trans (Nat.add_le_add_right ((demandTrip G P i).shortest d w) _)⟩
    · exact (mul_le_mul_of_nonneg_left ub (by positivity)).trans (le_of_eq (by ring))
  · refine ⟨∅,empty_subset _,?_,by simp only [card_empty,Nat.cast_zero]; positivity⟩
    intro e _ d w
    generalize e.1 = x at w ⊢
    generalize e.2 = y at w ⊢
    cases w with
    | nil => exact ⟨_,.nil _,Nat.zero_le _⟩
    | cons h _ => exact (hw ((G.bounds _ h).1.trans (G.bounds _ h).2)).elim

end
end MLWAS
