import DynamicSpanners.Edits.Lift
namespace DynamicSpanners.Plan
open Finset

variable {V : Type*} [LinearOrder V] [Fintype V]

theorem stability {p : Plan} {q : State V p} {D W z : ℕ} (m b : Mode) (S : ℕ → Finset V)
    (sm : ∀ d, m = .three ∨ (S d).card ≤ z) (sb : ∀ d, b = .three ∨ (S d).card ≤ z)
    (cb : cost b W z ≤ cost m W z) (fit : p.Fits D) (bd : p.Bounded W D)
    (v : p.Valid q) (deg : Degree (p.input q) D) (g : Graph V) (new : Degree g D) :
    edits (p.output m b S q) (p.output m b S (p.update q g)) ≤
      cost m W z * p.traffic q (p.update q g) := by
  induction p generalizing D g with
  | base d =>
    exact (bottom_lift b d (S d) (sb d) q g (W := W) (fun x => (deg x).trans bd)
        (fun x => (new x).trans bd)).trans (Nat.mul_le_mul_right _ cb)
  | layer s t d r ih =>
    obtain ⟨gs,w⟩ := q
    obtain ⟨cap,fit⟩ := fit
    obtain ⟨le,bd⟩ := bd
    obtain ⟨pack,len,v,eq⟩ := v
    obtain ⟨_,l,c,_⟩ := refresh_spec g pack (by rw [len]; exact fun x => (new x).trans cap) d
    have old := remnant_degree d gs
    rw [len,← eq] at old
    have next := remnant_degree d (refresh s gs g)
    rw [l,len] at next
    have h := ih fit bd v old _ next
    have k := group_lift m (S d) le (sm d) g (packed_slots pack le)
    simp only [output,update,traffic,c,Nat.mul_add]
    exact (edits_union ..).trans (Nat.add_le_add k h)

/-- Number of insertions and removals of actual selected graph witnesses, irrespective of hits. -/
theorem recourse {p : Plan} {q : State V p} {W z : ℕ} (m : Mode) (S : ℕ → Finset V)
    (sm : ∀ d, m = .three ∨ (S d).card ≤ z) (fit : p.Fits (Fintype.card V))
    (bd : p.Bounded W (Fintype.card V)) (v : p.Valid q) (g : Graph V) :
    edits (p.output m m S q) (p.output m m S (p.update q g)) ≤
      cost m W z * (p.factor * edits (p.input q) g) := by
  have h : Degree g (Fintype.card V) := fun _ => card_le_univ _
  exact (stability m m S sm sm le_rfl fit bd v (fun _ => card_le_univ _) g h).trans
    (Nat.mul_le_mul_left _ (advance fit v g h).2.2)

theorem recourse42 {a : ℕ} (large : 16*(a+7) ≤ (Fintype.card V).log2)
    (S : ℕ → Finset V) (g : Graph V) :
    let n := Fintype.card V
    let q := root4 n
    let h := scale a n
    let l := height n
    let p := three q (q^2*h) 2 l
    ∀ state : State V p, p.Valid state →
    edits (p.output .three .three S state) (p.output .three .three S (p.update state g)) ≤
      (8+8*(2*q^3*h))*(2*4^l*edits (p.input state) g) := by
  let n := Fintype.card V
  let q := root4 n
  let h := scale a n
  let l := height n
  obtain ⟨nq,_,xh,_,hq,hp,depth,_,_⟩ := arithmetic large (T := 0) (Nat.zero_le _)
  have cap : Fintype.card V * 2 ≤ q*q*(q^2*h) :=
    (Nat.mul_le_mul nq hp).trans (le_of_eq (by unfold q h n; ring))
  obtain ⟨fit,bd⟩ := three_fit (by decide : 0 < 2) depth cap
  have f := (three_budget nq xh hq hp 2 l).2.2
  dsimp only
  intro state valid
  change Bounded (2*q*(q^2*h)) _ _ at bd
  have e := recourse (z := 0) .three S (fun _ => .inl rfl) fit bd valid g
  rw [show 2*q*(q^2*h) = 2*q^3*h by ring] at e
  exact e.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_of_succ_le f)))

end DynamicSpanners.Plan
