import DynamicSpanners.Edits.Ledger

namespace DynamicSpanners.Plan
open Finset
variable {V : Type*} [LinearOrder V] [Fintype V]

/-- Use the same deletion-first single-group refresh at the bottom, with capacity W.
The equation links its actual resulting state to the base case of Plan.update. -/
theorem base_realized (g h : Graph V) {W : ℕ} (a : Degree g W) (b : Degree h W) :
    refresh W [g] h = [h] := by
  have p : Packed W [g] := ⟨a,by simp [combine],trivial⟩
  obtain ⟨_,l,e,_⟩ := refresh_spec h p (by simpa using b) 0
  cases eq : refresh W [g] h with
  | nil => simp [eq] at l
  | cons x xs =>
    rw [eq] at l e
    have n : xs = [] := List.length_eq_zero_iff.mp (by simpa using l)
    subst xs
    simp [combine] at e
    rw [e]

noncomputable def writes (W : ℕ) (S : ℕ → Finset V) :
    (p : Plan) → State V p → Graph V → ℕ
  | base d,h,g => charge d (S d) W [h] g
  | layer s _ d r,(gs,w),g =>
      charge d (S d) s gs g + r.writes W S w (remnant d (refresh s gs g))

theorem writes_le {p : Plan} {q : State V p} {W D : ℕ} (S : ℕ → Finset V)
    (fit : p.Fits D) (bd : p.Bounded W D) (v : p.Valid q) (a : Degree (p.input q) D)
    (g : Graph V) (b : Degree g D) :
    p.writes W S q g ≤ (13+12*W)*p.traffic q (p.update q g) := by
  induction p generalizing D g with
  | base d =>
    have h : Slots W [q] := by
      intro h m
      have eq := List.mem_singleton.mp m
      subst h
      exact fun x => (a x).trans bd
    have z := charge_bound d (S d) le_rfl h g
    have e : combine [q] = (q : Graph V) := Finset.union_empty _
    rw [e] at z
    exact z
  | layer s t d r ih =>
    obtain ⟨gs,w⟩ := q
    obtain ⟨cap,fit⟩ := fit
    obtain ⟨le,bd⟩ := bd
    obtain ⟨pack,len,v,eq⟩ := v
    obtain ⟨_,l,c,_⟩ := refresh_spec g pack (by rw [len]; exact fun x => (b x).trans cap) d
    have old := remnant_degree d gs
    rw [len,← eq] at old
    have next := remnant_degree d (refresh s gs g)
    rw [l,len] at next
    have tail := ih fit bd v old _ next
    have head := charge_bound d (S d) le (packed_slots pack le) g
    simp only [writes,traffic,update,c,Nat.mul_add]
    exact Nat.add_le_add head tail

theorem writes42 {a : ℕ} (large : 16*(a+7) ≤ (Fintype.card V).log2)
    (S : ℕ → Finset V) (g : Graph V) :
    let n := Fintype.card V
    let q := root4 n
    let h := scale a n
    let l := height n
    let W := 2*q^3*h
    let p := three q (q^2*h) 2 l
    ∀ state : State V p, p.Valid state →
    p.writes W S state g ≤ (13+12*W)*(2*4^l*edits (p.input state) g) := by
  let n := Fintype.card V
  let q := root4 n
  let h := scale a n
  let l := height n
  obtain ⟨nq,_,xh,_,hq,hp,depth,_,_⟩ := arithmetic large (T := 0) (Nat.zero_le _)
  have cap : Fintype.card V * 2 ≤ q*q*(q^2*h) :=
    (Nat.mul_le_mul nq hp).trans (le_of_eq (by unfold q h n; ring))
  obtain ⟨fit,bd⟩ := three_fit (by decide : 0 < 2) depth cap
  have f := (three_budget nq xh hq hp 2 l).2.2
  change Bounded (2*q*(q^2*h)) _ _ at bd
  rw [show 2*q*(q^2*h) = 2*q^3*h by ring] at bd
  dsimp only
  intro state valid
  have a := writes_le S fit bd valid (fun _ => card_le_univ _) g (fun _ => card_le_univ _)
  have b := (advance fit valid g (fun _ => card_le_univ _)).2.2
  exact a.trans (Nat.mul_le_mul_left _ (b.trans (Nat.mul_le_mul_right _ (Nat.le_of_succ_le f))))

end DynamicSpanners.Plan
