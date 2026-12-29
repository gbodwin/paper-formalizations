import SubsetFT.OmittedLeaf
namespace SubsetFT.LeafCore
open Scale Select Review Uniform Rect
variable {n L : Nat} {p s t u v x : Fin n} {G : Rel n} {l R : Hit.V n}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {w : Cost n A}

/-- Diamond 0–{1,2}–3, a chain up to p, then one pendant edge
to every vertex strictly above p. All edges have length one. -/
def up (p i j : Fin n) :=
  (i.val = 0 ∧ (j.val = 1 ∨ j.val = 2)) ∨
  ((i.val = 1 ∨ i.val = 2) ∧ j.val = 3) ∨
  (3 ≤ i.val ∧ i.val < p.val ∧ j.val = i.val+1) ∨
  (i = p ∧ p.val < j.val)

def graph (p : Fin n) : Rel n := fun i j => up p i j ∨ up p j i

theorem shape (p : Fin n) : Regime false (graph p) (unit n) := by
  refine ⟨by simp,fun _ => ⟨?_,fun _ _ e => e.symm,fun _ _ => rfl⟩⟩
  intro i
  simp only [graph,up]
  omega

theorem pendant (hp : 3 ≤ p.val) (ht : p.val < t.val) :
    ∀ i j, graph p i t → graph p t j → i = j := by
  intro i j e f
  simp only [graph,up,Fin.ext_iff] at *
  omega

omit [LE A] [Scale A] in
/-- A fault in the common chain disconnects every target. -/
theorem barrier (hs : s.val = 0) (ht : p.val < t.val)
    (hx : 3 ≤ x.val) (le : x.val ≤ p.val) {a}
    (q : Walk (cut (graph p) (.vertex x)) w s t a) : False := by
  suffices ∀ {v c}, Walk (cut (graph p) (.vertex x)) w s v c → v.val < x.val by
    have := this q
    omega
  intro v c r
  induction r with
  | nil => omega
  | step _ e ih =>
    simp only [cut,graph,up,live,Fin.ext_iff] at e
    omega

/-- Rank is constant on the two alternative vertices, and grows by
one per step down the chain. This lower bound applies to arbitrary walks. -/
def rank (p i : Fin n) := min p.val (max 2 i.val)

theorem far (hp : 3 ≤ p.val) (ht : p.val < t.val) (hx : x.val ≤ 2)
    (near : Within (graph p) (unit n) x t L) : p.val ≤ L+2 := by
  obtain ⟨d,q,le⟩ := near
  have h : ∀ {v c}, Walk (graph p) (unit n) x v c → rank p v ≤ rank p x + c := by
    intro v c r
    induction r with
    | nil => exact Nat.le_refl _
    | @step i j _ _ e ih =>
      have inc : rank p j ≤ rank p i + 1 := by
        simp only [rank,graph,up,Fin.ext_iff] at *
        omega
      exact Nat.le_trans inc (Nat.succ_le_succ ih)
  have k := h q
  unfold rank at k
  omega

def leaves (p : Fin n) := Comb.tailSet (show n-(p.val+1) ≤ n by omega)

theorem targets (p : Fin n) : (leaves p).Nodup ∧ (leaves p).length = n-(p.val+1) ∧
    ∀ t, t ∈ leaves p ↔ p.val < t.val := by
  obtain ⟨a,b,c⟩ := Comb.tail_spec (show n-(p.val+1) ≤ n by omega)
  exact ⟨a,b,fun t => (c t).trans (by omega)⟩

/-- The actual suffix set at line 670 is empty. There is no surviving
near fault on the original path to *any* target. -/
theorem emptySuffix (hs : s.val = 0) (len : L+2 < p.val)
    (pos : Positive (graph p) w) :
    ¬ Suffix.H₂ (graph p) w [s] (leaves p) L u v := by
  rintro ⟨i,t,hi,ht,x,k,l,orig,mem,near,now,_⟩
  obtain rfl := List.mem_singleton.mp hi
  have endT := ((targets p).2.2 t).mp ht
  have gt : 3 ≤ x.val := by
    apply Nat.le_of_not_gt
    intro small
    have := far (by omega) endT (by omega) near
    omega
  by_cases ge : x.val ≤ p.val
  · exact barrier hs endT gt ge now.choose_spec.2.1
  have nt : t ≠ x := by
    apply Ne.symm
    apply Suffix.liveEnd now
    rintro rfl
    have a := now.choose_spec.1.1
    omega
  exact avoid pos (pendant (by omega) (by omega : p.val < x.val)) (by omega) nt orig mem

end SubsetFT.LeafCore
