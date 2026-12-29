import Ledger.Rows
noncomputable section
namespace PolynomialVFT.Ledger
open SimpleGraph Finset Propagation VFTSpanners
attribute [local instance] Classical.propDecidable
variable {V : Type} [DecidableEq V] [Fintype V]

def sources (V : Type) [Fintype V] := (univ : Finset V) ×ˢ ({0} : Finset ℕ)
def hop (t : ℕ) : Test V := fun E e => Votes t univ E e
def ask (t : ℕ) (z : State V) (e : Sym2 V) := z.rows ((ends e).1,0) ((ends e).2,t)

def process (t : ℕ) : List (Sym2 V) → State V
  | [] => (vertical univ t).toList.foldl push (initRows (nodes univ t) (sources V))
  | e::l =>
    let z := process t l
    if ask t z e then z else (additions univ t e).toList.foldl push z

theorem decision {t : ℕ} {E : Labels V} {z : State V}
    (h : Rows z (nodes univ t) (sources V) (arcs univ t E)) (e : Sym2 V) :
    hop t E e ↔ ¬ ask t z e = true := by
  let u := (ends e).1
  let v := (ends e).2
  have he : s(u,v) = e := label e
  have hh : ask t z e = true ↔ Layer (edgeGraph E) univ t u v := by
    rw [ask,h.exactRows _ (by simp [sources])]
    exact ⟨project (by omega) (mem_univ u),route (by omega)⟩
  rw [hh,hop,Votes,and_iff_right (subset_univ _)]
  apply not_congr
  simp only [Reach,← layers]
  constructor
  · rintro ⟨a,b,hab,hl⟩
    rcases Sym2.eq_iff.mp (hab.trans he.symm) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hl
    · exact layer_symm hl
  · exact fun hl => ⟨u,v,he,hl⟩

theorem process_spec (t : ℕ) (l : List (Sym2 V)) (hl : l.Nodup) :
    let U := nodes (univ : Finset V) t
    let D := sources V
    let E := run (hop t) l
    Rows (process t l) U D (arcs univ t E) ∧
      charge U D (process t l) ≤ (18*D.card+4)*U.card + (14*D.card+4)*(2*t)*E.card := by
  let U := nodes (univ : Finset V) t
  let D := sources V
  induction l with
  | nil =>
    have h : D ⊆ U := by
      intro x hx
      simp [D,sources] at hx
      obtain ⟨u,rfl⟩ := hx
      simp [U,nodes]
    obtain ⟨hi,hc⟩ := initRows_spec h
    have hh : vertical univ t ⊆ U ×ˢ U := network_start (univ : Finset V) t ▸ all_inside (univ : Finset V) t ∅
    obtain ⟨ha,hb⟩ := feed hi (vertical univ t) hh
    have hv : (vertical (univ : Finset V) t).card ≤ U.card := by
      apply le_trans card_image_le
      simp [U,nodes]
      exact Nat.mul_le_mul_left _ (by omega)
    rw [empty_union] at ha
    simp only [process,run,network_start,card_empty,mul_zero,add_zero]
    refine ⟨ha,hb.trans ?_⟩
    rw [hc]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ hv) _).trans_eq (by ring)
  | cons e l ih =>
    obtain ⟨he,hl⟩ := List.nodup_cons.mp hl
    obtain ⟨hv,hc⟩ := ih hl
    let E := run (hop t) l
    have hd := decision hv e
    by_cases ha : ask t (process t l) e = true
    · simp only [process,ha,↓reduceIte,run,hd,not_true_eq_false]
      exact ⟨hv,hc⟩
    have hb : additions univ t e ⊆ U ×ˢ U :=
      (subset_union_right (s₁:=arcs univ t E)).trans
        ((network_push univ t E e) ▸ all_inside univ t (insert e E))
    obtain ⟨hg,hh⟩ := feed hv _ hb
    have hn : e ∉ E := fun hm => he (List.mem_toFinset.mp (subset_run _ _ hm))
    have hu : (additions univ t e).card ≤ 2*t := by
      simpa using additions_size (univ : Finset V) t e
    simp only [process,run,ite_eq_right ha,ite_eq_left (hd.mpr ha),network_push]
    refine ⟨hg,hh.trans ?_⟩
    rw [card_insert_of_notMem hn]
    exact (Nat.add_le_add hc (Nat.mul_le_mul_left _ hu)).trans_eq (by ring)
end PolynomialVFT.Ledger
