import LocalError.BuildTwo
namespace LocalError.Ordered
open SimpleGraph Finset
variable {n : ℕ}

abbrev Table (n : ℕ) := List (Sym2 (Fin n) × ℚ)

def graph (L : Table n) : SimpleGraph (Fin n) :=
  fromEdgeSet (↑(L.map Prod.fst).toFinset : Set (Sym2 (Fin n)))

instance (L : Table n) : DecidableRel (graph L).Adj :=
  fun a b => inferInstanceAs (Decidable (s(a,b) ∈ (L.map Prod.fst).toFinset ∧ a ≠ b))

def weight (L : Table n) (e : Sym2 (Fin n)) :=
  match L.find? (fun r => decide (r.1 = e)) with
  | none => (1 : ℚ)
  | some r => r.2

def clean (L : Table n) : Bool :=
  decide ((L.map Prod.fst).Nodup) && L.all fun r => decide (0 < r.2 ∧ ¬r.1.IsDiag)

def run (L : Table n) (P : Finset (Fin n × Fin n)) : Option (Finset (Sym2 (Fin n))) :=
  if clean L then some (build (graph L) (List.finRange n) (weight L) P) else none

theorem pos (L : Table n) (h : clean L = true) (e : Sym2 (Fin n)) : 0 < (weight L e : ℝ) := by
  rw [clean,Bool.and_eq_true] at h
  unfold weight
  split
  · norm_num
  next r hr =>
    have hm := List.mem_of_find?_eq_some hr
    have hh := of_decide_eq_true (List.all_eq_true.mp h.2 r hm)
    exact_mod_cast hh.1

theorem entry (L : Table n) (h : clean L = true) (r : Sym2 (Fin n) × ℚ) (hr : r ∈ L) :
    weight L r.1 = r.2 := by
  rw [clean,Bool.and_eq_true] at h
  have hn : (L.map Prod.fst).Nodup := of_decide_eq_true h.1
  unfold weight
  split
  next he =>
    have hh := List.find?_eq_none.mp he r hr
    simp at hh
  next a he =>
    have ha := List.mem_of_find?_eq_some he
    have eq : a.1 = r.1 := by simpa using List.find?_some he
    exact congrArg Prod.snd (List.inj_on_of_nodup_map hn ha hr eq)

noncomputable def model (L : Table n) (h : clean L = true) : Network (Fin n) :=
  ⟨graph L,fun e => (weight L e : ℝ),pos L h⟩

theorem run_spec (L : Table n) (h : clean L = true) (P : Finset (Fin n × Fin n)) :
    ∃ H, run L P = some H ∧ (model L h).Spans P H 2 ∧
      H.card^3 ≤ 16^3 * n^3 * P.card := by
  let _ : DecidableRel (model L h).G.Adj := inferInstanceAs (DecidableRel (graph L).Adj)
  have hb := build_spec (N := model L h) (w := weight L) List.mem_finRange (fun _ => rfl) P
  rw [run,ite_eq_left h]
  have hc := hb.2
  rw [Fintype.card_fin] at hc
  exact ⟨_,rfl,hb.1,hc⟩
end LocalError.Ordered
