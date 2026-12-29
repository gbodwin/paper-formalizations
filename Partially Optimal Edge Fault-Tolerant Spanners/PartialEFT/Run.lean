import PartialEFT.Hop

namespace PartialEFT.Graph
open Finset
open scoped ENNReal
variable {V E : Type} [LinearOrder E] [LinearOrder V] [Fintype V]

/-- The counter counts invocations of the hop search. -/
def decideCut (G : Graph V E) (e : E) (r : ℕ) (H : Finset E) (f : ℕ) : Bool × ℕ :=
  match G.search H (G.left e) (G.right e) r with
  | none => (true,1)
  | some path => match f with
    | 0 => (false,1)
    | g+1 =>
      let z := decideCut G e r (H \ path.toFinset) g
      (z.1,z.2+1)

theorem decideCut_spec (G : Graph V E) (e : E) (r : ℕ) (H : Finset E) (f : ℕ) :
    ((G.decideCut e r H f).1 = true → ∃ F ⊆ H, F.card ≤ r*f ∧ G.Cut H e r F) ∧
    ((G.decideCut e r H f).1 ≠ true → ∀ F : Finset E, F.card ≤ f →
      ∃ p, G.Short (H \ F) e r p) := by
  induction f generalizing H with
  | zero =>
    rw [decideCut]
    split
    · rename_i no
      exact ⟨fun _ => ⟨∅,empty_subset _,by simp,fun _ hp =>
        search_no no (by simpa using hp)⟩,fun n => (n rfl).elim⟩
    · rename_i p yes
      refine ⟨by simp,fun _ F hf => ?_⟩
      have z : F = ∅ := by simpa using hf
      exact ⟨p,by simpa [Short,z] using search_yes yes⟩
  | succ f ih =>
    rw [decideCut]
    split
    · rename_i no
      exact ⟨fun _ => ⟨∅,empty_subset _,by simp,fun _ hp =>
        search_no no (by simpa using hp)⟩,fun n => (n rfl).elim⟩
    · rename_i path hit
      have h := search_yes hit
      let S := path.toFinset
      have hs : S ⊆ H := fun _ hd => h.1.2 _ (List.mem_toFinset.mp hd)
      obtain ⟨yes,no⟩ := ih (H \ S)
      constructor
      · intro a
        obtain ⟨F,i,j,l⟩ := yes a
        refine ⟨F ∪ S,union_subset (i.trans sdiff_subset) hs,?_,?_⟩
        · have m : S.card ≤ r := (List.toFinset_card_le _).trans h.2
          rw [Nat.mul_succ]
          exact (card_union_le _ _).trans (Nat.add_le_add j m)
        · intro p hp
          apply l p
          refine ⟨hp.1, fun d hd => ?_⟩
          have := hp.2 d hd
          simp only [mem_sdiff,mem_union] at this ⊢
          tauto
      · intro a F hf
        by_cases hF : ∃ d ∈ F, d ∈ S
        · obtain ⟨d,i,j⟩ := hF
          obtain ⟨p,⟨w,m⟩,len⟩ := no a (F.erase d) (by rw [card_erase_of_mem i]; omega)
          refine ⟨p,⟨w,fun x hx => ?_⟩,len⟩
          have k := m x hx
          simp only [mem_sdiff,mem_erase] at k ⊢
          grind
        · refine ⟨path,⟨h.1.1,fun d hd =>
            mem_sdiff.mpr ⟨h.1.2 _ hd,fun i =>
              hF ⟨d,i,List.mem_toFinset.mpr hd⟩⟩⟩,h.2⟩

theorem decideCut_calls (G : Graph V E) (e : E) (r : ℕ) (H : Finset E) (f : ℕ) :
    (G.decideCut e r H f).2 ≤ H.card+1 := by
  induction f generalizing H with
  | zero => rw [decideCut]; split <;> simp
  | succ f ih =>
    rw [decideCut]
    split
    · simp
    · rename_i path hit
      obtain ⟨⟨w,sub⟩,_⟩ := search_yes hit
      have ne : path ≠ [] := by
        rintro rfl
        have eq : G.left e = G.right e := by
          generalize G.left e = s at *
          generalize G.right e = t at *
          cases w; rfl
        exact G.loopless e eq
      have pos : 0 < path.toFinset.card := card_pos.mpr (by simpa using ne)
      have ss : path.toFinset ⊆ H := fun _ h => sub _ (List.mem_toFinset.mp h)
      have sz := card_le_card ss
      have m := ih (H \ path.toFinset)
      rw [card_sdiff_of_subset ss] at m
      simp only
      omega

def timedScan (G : Graph V E) (r f : ℕ) : List E → Finset E × ℕ
  | [] => (∅,0)
  | e :: p =>
    let old := timedScan G r f p
    let test := G.decideCut e r old.1 f
    (if test.1 then insert e old.1 else old.1, old.2+test.2)

def run (G : Graph V E) (r f : ℕ) (D : Finset E) :=
  G.timedScan r f (D.sort (· ≤ ·)).reverse

def gate (G : Graph V E) (r f : ℕ) (H : Finset E) (e : E) :=
  (G.decideCut e r H f).1 = true

theorem agrees (G : Graph V E) (r f : ℕ) (p : List E) :
    (G.timedScan r f p).1 = scan (G.gate r f) p := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    simp only [timedScan,scan,ih,gate]
    split <;> simp_all

theorem outer_calls (G : Graph V E) (r f : ℕ) (p : List E) :
    (G.timedScan r f p).1.card ≤ p.length ∧ (G.timedScan r f p).2 ≤ p.length^2 := by
  induction p with
  | nil => simp [timedScan]
  | cons e p ih =>
    let z := G.timedScan r f p
    have a := G.decideCut_calls e r z.1 f
    have b := card_insert_le e z.1
    change z.1.card ≤ p.length ∧ z.2 ≤ p.length^2 at ih
    change (if (G.decideCut e r z.1 f).1 then insert e z.1 else z.1).card ≤ p.length+1 ∧
      z.2 + (G.decideCut e r z.1 f).2 ≤ (p.length+1)^2
    constructor
    · split <;> omega
    · nlinarith [ih.1,ih.2]

theorem table_rows (G : Graph V E) (D : Finset E) (t : V) (i : ℕ) :
    (G.table D t i).length ≤ Fintype.card V := by
  cases i with
  | zero =>
    have : Nonempty V := ⟨t⟩
    exact Fintype.card_pos
  | succ i =>
    rw [table]
    exact (List.length_filterMap_le _ _).trans (by simp)

theorem theorem16 [Fintype E] {w : E → ℝ≥0∞} {k f : ℕ}
    (G : Graph V E) (hw : Monotone w) (hn : 0 < Fintype.card V)
    (hk : 0 < k) (hf : 0 < f) (D : Finset E) :
    let z := G.run (2*k-1) f D
    G.EFT w D z.1 f (2*k-1) ∧ Size (Fintype.card V) z.1.card k ((2*k-1)*f) ∧
      z.2 ≤ D.card^2 := by
  let r := 2*k-1
  have spec : G.Spec w f r (r*f) (G.gate r f) := by
    constructor
    · intro H e _
      exact (G.decideCut_spec e r H f).1
    · intro H e lt a F hF s t l
      obtain ⟨p,h,len⟩ := (G.decideCut_spec e r H f).2 a F hF
      exact follow l _ (cheap hw lt h len)
  obtain ⟨h,_,b,c⟩ := correctness (by unfold r; omega : 0 < r) spec D
  have eq : r+1 = 2*k := by unfold r; omega
  rw [eq] at b
  have size := theorem41 hn hk (Nat.mul_pos (by unfold r; omega) hf) b c
  unfold run
  simp only [agrees]
  exact ⟨h,size,by simpa using (G.outer_calls r f (D.sort (· ≤ ·)).reverse).2⟩

end PartialEFT.Graph
