import VFTEmulators.FanGrowth
namespace VFTEmulators.Online
open Finset
noncomputable section
open scoped Classical
namespace Schedule
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  {d : ℕ} (L : Schedule I V) (R : Trace I V) (c : Coins I V d) (f : ℕ)

abbrev State (V : Type) := Graph V × Graph V

def startAt (r : ℕ) : State V :=
  let P := univ.filter fun j => R.takes j ∧ L.time j < r
  let S := P.image L.label
  (S, S ∪ P.biUnion (L.bonus R c))

def put (s : State V) (i : I) (F : Finset V) : State V :=
  let S := insert (L.label i) s.1
  (S, insert (L.label i) s.2 ∪
    pairs d (fun _ x y => c (i,x,y)) S.toList (L.ends i).1 (L.ends i).2 F)

/-- The priority function is fixed in advance. Fall back to any forcing
set if the preferred set fails. Inspection does not read the trace. -/
def inspect (prefer : I → Finset V) (s : State V) (i : I) : State V :=
  let P := forces L.input s.2 unitW f 5 (L.ends i).1 (L.ends i).2
  if P (prefer i) then L.put c s i (prefer i)
  else if h : ∃ F, P F then L.put c s i h.choose else s

def tick (prefer : I → Finset V) (s : State V) (r : ℕ) : State V :=
  if h : ∃ i, L.time i = r then L.inspect c f prefer s h.choose else s

def run (prefer : I → Finset V) (r : ℕ) :=
  (List.range r).foldl (L.tick c f prefer) (∅,∅)

omit [DecidableEq I] in
theorem put_eq (i : I) :
    L.put c (L.startAt R c (L.time i)) i (R.fault i) =
      (insert (L.label i) (L.sp R i),insert (L.label i) (L.emulator R c i) ∪ L.bonus R c i) := by
  change (_,insert _ (L.emulator R c i) ∪
    pairs d (fun _ x y => c (i,x,y)) (insert (L.label i) (L.sp R i)).toList
      (L.ends i).1 (L.ends i).2 (R.fault i)) = _
  simp only [pairs,links,bonus,offered,Finset.toList_toFinset,and_assoc]
  rfl

omit [DecidableEq I] in
theorem run_eq (h : L.Legal R c f) (r : ℕ) :
    L.run c f R.fault r = L.startAt R c r := by
  induction r with
  | zero => simp [run,startAt]
  | succ r ih =>
    unfold run at ih ⊢
    rw [List.range_succ,List.foldl_append,ih,List.foldl_cons,List.foldl_nil]
    unfold tick
    split
    · rename_i hex
      let i := hex.choose
      have e : L.time i = r := hex.choose_spec
      change L.inspect c f R.fault _ i = _
      rw [← e]
      unfold inspect
      dsimp only
      change (if forces L.input (L.emulator R c i) unitW f 5 (L.ends i).1 (L.ends i).2
        (R.fault i) then _ else _) = _
      by_cases t : R.takes i
      · rw [ite_eq_left ((h.2 i).1 t),put_eq]
        have eq : (univ.filter fun j => R.takes j ∧ L.time j < L.time i+1) =
            insert i (L.past R i) := by
          ext j
          simp only [mem_filter,mem_univ,true_and,mem_insert,past_iff]
          have hj : L.time j = L.time i → j = i := fun ht => h.1.1 ht
          grind
        unfold startAt
        simp only [eq,image_insert,biUnion_insert]
        simp only [sp,emulator,Prod.mk.injEq,true_and]
        ext
        simp only [mem_insert,mem_union]
        tauto
      · have no : ¬ ∃ F, forces L.input (L.emulator R c i) unitW f 5 (L.ends i).1
            (L.ends i).2 F := by
          rintro ⟨F,size,a,b,far⟩
          exact far.not_ge ((h.2 i).2 t F size a b)
        rw [ite_eq_right (fun p => no ⟨_,p⟩)]
        split
        · rename_i contra
          exact (no contra).elim
        have eq : (univ.filter fun j => R.takes j ∧ L.time j < L.time i+1) =
            (univ.filter fun j => R.takes j ∧ L.time j < L.time i) := by
          ext j
          simp only [mem_filter,mem_univ,true_and]
          have hj : L.time j = L.time i → j = i := fun ht => h.1.1 ht
          grind
        unfold startAt
        rw [eq]
    · rename_i miss
      have eq : (univ.filter fun j => R.takes j ∧ L.time j < r+1) =
          (univ.filter fun j => R.takes j ∧ L.time j < r) := by
        ext j
        simp only [mem_filter,mem_univ,true_and]
        have hj : L.time j ≠ r := fun ht => miss ⟨_,ht⟩
        rw [show L.time j < r+1 ↔ L.time j < r by omega]
      unfold startAt
      rw [eq]

end Schedule

theorem implemented {m d : ℕ} (c : Tape m d) (i : Job m) :
    (plan m).run c 2 faults (time i) = (priorEdges c i,H c i) :=
  (plan m).run_eq (record c) c 2 (legal c) (time i)
end
end VFTEmulators.Online
