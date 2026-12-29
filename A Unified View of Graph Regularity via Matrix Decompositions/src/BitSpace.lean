import BitTick
namespace GraphRegularity.Occ.Stack

def sizeS (s : State) :=
  s.input.length+s.buffer.length+s.before+s.spent+s.out.length

def sizeT (s : Tr.Config) := s.input.length+s.saved.length+s.out.length

def sizeC (s : Tag.Config) :=
  s.pending.length+s.reference.length+s.saved.length+s.tmp.length+s.out.length

def used : Device → ℕ
  | .load p e r => p.length+e.length+r.length
  | .join r e => r.length+e.length
  | .transpose s => sizeT s
  | .compare g s => g.length+sizeC s
  | .compact g r s => g.length+r.length+sizeS s

theorem sizeStep (s : State) : sizeS (step s) ≤ sizeS s + 1 := by
  fun_cases step s <;> simp [sizeS]
  all_goals first | omega | (split <;> (try simp) <;> omega)

theorem sizeTrans (s : Tr.Config) : sizeT (Tr.move s) ≤ sizeT s + 1 := by
  unfold Tr.move
  split <;> simp [sizeT] <;> omega

theorem sizeTag (s : Tag.Config) : sizeC (Tag.move s) ≤ sizeC s + 1 := by
  unfold Tag.move
  split <;> simp [sizeC] <;> omega

theorem growth (s : Device) : used (cycle s) ≤ used s + 1 := by
  cases s with
  | compact g r s =>
    simp only [cycle,used]
    have := sizeStep s
    omega
  | compare g s =>
    have := sizeTag s
    by_cases h : s.pc = .stop
    · cases e : s.pending <;> cases f : s.tmp <;> cases a : s.out <;>
        simp [cycle,h,e,f,a,used,sizeC,sizeS,start]; omega
    · simp only [cycle,h,↓reduceIte,used]; omega
  | transpose s =>
    have := sizeTrans s
    by_cases h : s.pc = .stop
    · cases e : s.saved <;> simp [cycle,h,e,used,sizeC,Tag.beginOn,sizeT]
    · simp only [cycle,h,↓reduceIte,used]; omega
  | join r e => cases r <;> simp [cycle,used,sizeT]; omega
  | load p e r => cases p <;> simp [cycle,used] <;> omega

theorem space (s : Device) (t : ℕ) : used (cycle^[t] s) ≤ used s + t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact (growth _).trans (Nat.add_le_add_right ih 1)

variable {n : ℕ} [NeZero n]
def storage (n : ℕ) := maxTags n*(n+1)+budget n

theorem memory (c : Occ.Config (Fin n) n) (P : Part (Fin n)) (t : ℕ) (ht : t ≤ budget n) :
    used (cycle^[t] (.load (encodePart P) (extra c P) [])) ≤ storage n := by
  refine (space _ _).trans (Nat.add_le_add ?_ ht)
  have h := fieldCap c P
  rw [fields,List.length_append,priorLength] at h
  simp only [used,initLength,extra,Tr.packedLen,List.length_finRange,List.length_nil,Nat.add_zero]
  rw [← Nat.add_mul]
  exact Nat.mul_le_mul_right _ h

end GraphRegularity.Occ.Stack
