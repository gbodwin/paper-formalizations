import EpicFail.Normalization
import EpicFail.Short
noncomputable section
open scoped ENNReal
namespace EpicFail.Baseline
open EpicFail.Odd EpicFail.Short
variable {V : Type*} [DecidableEq V] {E H P : Edges V} {x y : V} {c : ℝ≥0∞}
  {t k : ℕ}

def HighGirth (E : Edges V) (k : ℕ) := ∀ C ⊆ E, Cycle C → 2*k < C.card

omit [DecidableEq V] in
theorem route_reaches (p : Route E unit x y c) : Reach E x y := by
  induction p with
  | nil => exact .refl _ _
  | step h _ ih => exact (Reach.edge h).trans ih

theorem route_support (p : Route E unit x y c) :
    ∃ n : ℕ, c = n ∧ ∃ P ⊆ E, P.card ≤ n ∧ Route P unit x y c ∧ Reach P x y := by
  induction p with
  | nil => exact ⟨0,by simp,∅,Finset.empty_subset _,by simp,.nil _,.refl _ _⟩
  | @step x y z c he _ ih =>
    obtain ⟨n,eq,P,sub,le,hp,_⟩ := ih
    have enlarge : ∀ {a b w}, Route P unit a b w → Route (insert s(x,y) P) unit a b w := by
      intro a b w r
      induction r with
      | nil => exact .nil _
      | step h _ h' => exact .step (Finset.mem_insert_of_mem h) h'
    have r := route_reaches (enlarge hp)
    refine ⟨n+1,by rw [eq,Nat.cast_add,Nat.cast_one,add_comm]; rfl,insert s(x,y) P,
      Finset.insert_subset_iff.mpr ⟨he,sub⟩,
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ le),
      .step (Finset.mem_insert_self _ _) (enlarge hp),?_⟩
    exact (Reach.edge (Finset.mem_insert_self _ _)).trans r

theorem representative (E : Edges V) (t : ℕ) (e : Sym2 V) :
    ∃ P ⊆ E, P.card ≤ t ∧
      (update E unit e < ↑(t+1 : ℕ) → update P unit e ≤ update E unit e) := by
  classical
  induction e using Sym2.inductionOn with
  | _ x y =>
    by_cases cheap : dist E unit x y < ↑(t+1 : ℕ)
    · have ex : ∃ n : ℕ, Route E unit x y n := by
        by_contra h
        apply cheap.not_ge
        apply le_dist
        intro c p
        obtain ⟨n,rfl,_⟩ := route_support p
        exact (h ⟨n,p⟩).elim
      let n := Nat.find ex
      have p : Route E unit x y n := Nat.find_spec ex
      have min : (n : ℝ≥0∞) ≤ dist E unit x y := by
        apply le_dist
        intro c r
        obtain ⟨m,rfl,_⟩ := route_support r
        exact Nat.cast_le.mpr (Nat.find_min' ex r)
      obtain ⟨m,eq,P,sub,size,walk,_⟩ := route_support p
      have cap : m < t+1 := Nat.cast_lt.mp (eq ▸ min.trans_lt cheap)
      exact ⟨P,sub,size.trans (by omega),fun _ => walk.bound.trans min⟩
    · exact ⟨∅,Finset.empty_subset _,by simp,fun h => (cheap h).elim⟩

theorem necessary (simple : ∀ x, s(x,x) ∉ E) (g : HighGirth E k)
    (sub : P ⊆ E) (he : s(x,y) ∈ E) (miss : s(x,y) ∉ P) (hk : 0 < k) :
    ↑(2*k-1+1 : ℕ) ≤ dist P unit x y := by
  apply le_dist
  intro c r
  obtain ⟨n,rfl,Q,qs,le,_,reach⟩ := route_support r
  have inc : insert s(x,y) Q ⊆ E := Finset.insert_subset_iff.mpr ⟨he,qs.trans sub⟩
  have no : s(x,y) ∉ Q := fun h => miss (qs h)
  obtain ⟨C,sc,cy,_⟩ := cycle_of_reach (fun x h => simple x (inc h))
    (Finset.mem_insert_self s(x,y) Q) (by rw [Finset.erase_insert no]; exact reach)
  have lt := (g C (sc.trans inc) cy).trans_le
    ((Finset.card_le_card sc).trans (Finset.card_insert_le _ _))
  exact Nat.cast_le.mpr (by omega)

omit [DecidableEq V] in
theorem convert (ok : ∀ e ∈ H, update E unit e < ↑(t+1 : ℕ) →
    update P unit e ≤ update E unit e) (high : ↑(t+1 : ℕ) ≤ dist P unit x y) :
    ↑(t+1 : ℕ) ≤ dist H (update E unit) x y := by
  have aux : ∀ {a b c}, Route H (update E unit) a b c → c < ↑(t+1 : ℕ) →
      dist P unit a b ≤ c := by
    intro a b c p
    induction p with
    | nil => simp
    | @step u v w c he _ ih =>
      intro h
      exact (triangle P unit u v w).trans (add_le_add
        (ok _ he ((le_add_right le_rfl).trans_lt h)) (ih ((le_add_left le_rfl).trans_lt h)))
  exact le_dist fun _ p => le_of_not_gt fun h => h.not_ge (high.trans (aux p h))

/-- Conditional lower bound in Theorem 1.1. A high-girth input with m edges
forces at least m/(2k−1) emulator edges, even allowing arbitrary shortcuts. -/
theorem lower (simple : ∀ x, s(x,x) ∉ E) (g : HighGirth E k) (hk : 0 < k)
    (h : Emulator E H unit (2*k-1)) : E.card ≤ H.card*(2*k-1) := by
  choose A sub size ok using representative E (2*k-1)
  let P := H.biUnion A
  have sp : P ⊆ E := Finset.biUnion_subset.mpr fun e _ => sub e
  have inc : E ⊆ P := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ x y =>
      by_contra miss
      have hi := necessary simple g sp he miss hk
      have large : ↑(2*k-1+1 : ℕ) ≤ dist H (update E unit) x y := by
        apply convert _ hi
        intro a ha cheap
        exact (update_anti (Finset.subset_biUnion_of_mem A ha) unit a).trans (ok _ cheap)
      have low := (h x y).2.trans (mul_le_mul_of_nonneg_left (direct he) bot_le)
      rw [show unit s(x,y) = 1 by rfl,mul_one] at low
      have bad := Nat.cast_le.mp (large.trans low)
      omega
  exact (Finset.card_le_card inc).trans
    (Finset.card_biUnion_le_card_mul _ _ _ (fun e _ => size e))

end EpicFail.Baseline
