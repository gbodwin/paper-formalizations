import OnlineReachabilityPreservers.WillowAshPack

/-! Combine the score classes without increasing the existing slot budget. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Ash
open Finset Comparison HalfCrossing Crest Willow
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p W : ℕ} {src rows : Family n p} {i : Fin p} {x y z w : Fin n}
open scoped Sigma.Lex
variable {M r : ℕ} {f : Score n p}

def charge (r : ℕ) := (r*5) * Crest.loss 5 (3*(r*5))

theorem flat (nd : ∀ i, (src i).Nodup) (sub : ∀ i, (rows i).Sublist (src i))
    (s : Sound rows) (hp : 0 < p) (long : p ≤ M) (cap : mass src ≤ M)
    (low : M ≤ r * mass rows) (q : Window src rows (M/p) f)
    (far : ∀ i z, z ∈ rows i → f i z < block src (M/p) i z)
    (clear : ∀ i z, z ∈ rows i → ∀ x, ¬ Nest src rows (M/p) f i z x) :
    RowBand.Flat n p 6 M (charge r) := by
  let W := M/p
  choose parts below disj width pay pair sep using fun i =>
    pack s (nd i) (sub i) (Nat.div_pos long hp) q (far i)
  let J := Σₗ i : Fin p, Slot src W i
  let parent (j : J) := j.fst
  let pieces (j : J) := parts j.fst j.snd
  have mono : Monotone parent := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    rcases Sigma.Lex.le_def.mp h with lt | ⟨eq,_⟩
    · exact lt.le
    exact eq.le
  have good : HalfBridgeFree (Before pieces) 6 := by
    refine legal parent mono
      (fun {j _ _} h => listBefore_of_sublist (paths := fun j => rows (parent j)) (cut := pieces)
        (s.1 _) (below j.fst j.snd) h) ?_ nd
      (fun j => (below j.fst j.snd).trans (sub _)) q s
      (fun {j _ _} h => pair j.fst h) ?_ clear
    · rintro ⟨i,a⟩ ⟨j,b⟩ x ne eq
      change i = j at eq
      subst j
      exact disj i (j := a) (k := b) (x := x) (fun e => ne (by subst b; rfl))
    rintro ⟨i,a⟩ ⟨j,b⟩ x y z w ne eq
    change i = j at eq
    subst j
    exact @sep i a b x y z w (fun e => ne (by subst b;rfl))
  have total : (∑ j, (pieces j).length) = ∑ i, ∑ j, (parts i j).length := by
    rw [Fintype.sum_equiv (ofLex : J ≃ (Σ i : Fin p, Slot src W i))
      (fun j => (pieces j).length) (fun j => (parts j.fst j.snd).length) (fun _ => rfl),
      Fintype.sum_sigma]
  have cover : M ≤ r*5*∑ j, (pieces j).length := by
    rw [total,mul_assoc]
    refine low.trans (Nat.mul_le_mul_left _ ?_)
    rw [mul_sum]
    exact sum_le_sum fun i _ => pay i
  have pos := hp.trans_le long
  obtain ⟨slots,room⟩ := capacity src hp long cap
  exact Crest.flat pieces (fun j => (below j.fst j.snd).nodup (s.1 _)) good pos
    (Nat.mul_pos (by decide : 0 < 3) (Nat.pos_of_mul_pos_right (pos.trans_le cover)))
    slots (room.trans ((Nat.mul_le_mul_left 3 cover).trans_eq (mul_assoc ..).symm))
    (fun j => width j.fst j.snd) cover


end OnlineReachabilityPreservers.Ash
