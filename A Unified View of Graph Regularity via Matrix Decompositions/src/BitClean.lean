import BitSpace
namespace GraphRegularity.Occ.Stack

def idle (g r : Tape) (k : ℕ) (o : Tape) : Device := .compact g r ⟨.stop,[],[],k,0,o⟩
def clean (o : Tape) := idle [] [] 0 o

/-- Clear one marker or scratch symbol on each transition after compaction. -/
def advance : Device → Device
  | .compact (_::g) r ⟨.stop,[],[],k,0,o⟩ => idle g r k o
  | .compact [] (_::r) ⟨.stop,[],[],k,0,o⟩ => idle [] r k o
  | .compact [] [] ⟨.stop,[],[],k+1,0,o⟩ => idle [] [] k o
  | d => cycle d

theorem liveStep (s : Device) (h : cycle s ≠ s) : advance s = cycle s := by
  unfold advance
  split <;> first | rfl | exact False.elim (h rfl)

theorem follow (s : Device) (t : ℕ) :
    ∃ u ≤ t, advance^[u] s = cycle^[t] s := by
  induction t generalizing s with
  | zero => exact ⟨0,le_rfl,rfl⟩
  | succ t ih =>
    by_cases h : cycle s = s
    · exact ⟨0,Nat.zero_le _,by rw [Function.iterate_fixed h]; rfl⟩
    obtain ⟨u,hu,e⟩ := ih (cycle s)
    exact ⟨u+1,Nat.succ_le_succ hu,by rw [Function.iterate_succ_apply,liveStep s h,
      Function.iterate_succ_apply cycle,e]⟩

theorem erase (g r : Tape) (k : ℕ) (o : Tape) :
    advance^[g.length+r.length+k] (idle g r k o) = clean o := by
  induction g with
  | cons b g ih =>
    rw [List.length_cons,show g.length+1+r.length+k=g.length+r.length+k+1 by omega,
      Function.iterate_succ_apply]
    exact ih
  | nil =>
    simp only [List.length_nil,zero_add]
    induction r with
    | cons b r ih =>
      rw [List.length_cons,show r.length+1+k=r.length+k+1 by omega,Function.iterate_succ_apply]
      exact ih
    | nil =>
      rw [List.length_nil,zero_add]
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply]
        exact ih

def time (n : ℕ) := storage n + budget n

variable {n : ℕ} [NeZero n]
theorem cleanRound (c : Occ.Config (Fin n) n) (he : c.e = Equiv.refl _) (P : Part (Fin n)) :
    advance^[time n] (.load (encodePart P) (extra c P) []) = clean (encodePart (tick c P).next) := by
  let d := Device.load (encodePart P) (extra c P) []
  obtain ⟨g,r,h⟩ := tickMachine c he P
  have mem := memory c P (budget n) le_rfl
  rw [h] at mem
  obtain ⟨u,hu,z⟩ := follow d (budget n)
  unfold d at z
  rw [h] at z
  let k := g.length+r.length+(1+n)
  have bound : k+u ≤ time n := by
    simp only [finished,used,sizeS,List.length_nil] at mem
    unfold time k; omega
  rw [← Nat.sub_add_cancel bound,Function.iterate_add_apply,Function.iterate_add_apply _ k u,z]
  have a := erase g r (1+n) (encodePart (tick c P).next)
  change advance^[_] (advance^[k] (idle g r (1+n) (encodePart (tick c P).next))) = _
  rw [show advance^[k] (idle g r (1+n) (encodePart (tick c P).next)) = _ from a]
  exact Function.iterate_fixed (show advance (clean _) = clean _ from rfl) _

end GraphRegularity.Occ.Stack
