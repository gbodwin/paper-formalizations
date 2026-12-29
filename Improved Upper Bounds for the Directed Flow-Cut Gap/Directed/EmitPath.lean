import Directed.EmitJournal
namespace Directed.Emit
open Online Fair Maker Height Adaptive Finset Witness
variable {V : Type} [Fintype V] [LinearOrder V] (G : V → V → Prop) [DecidableRel G]
    (cmp : ℚ → ℚ → Bool) (L : ℚ) {P : Finset (Pair V)} {U : Finset V}
    {w : Family V} {ρ : ℝ} {r : ℕ}

abbrev Frame (V : Type) [Fintype V] (L : ℚ) := Finset V × ℚ × Bundle V L

def Good (d : Frame V L) : Prop :=
  ∃ (P : Finset (Pair V)) (w : Family V),
    d.2.2.length = P.card ∧ d.2.2.map Prod.fst = (ordered P).map Subtype.val ∧
    Small (coeffBits (Fintype.card V) L) (4*d.2.1) ∧
    ∀ j : ↥P, ∃ m, d.2.2.lookup j.val = some m ∧ Valid G L d.1 w d.2.1 j.val m

def traverse : ℕ → Finset (Pair V) → Finset V → Family V → ℚ → Journal (Frame V L) (Finset V)
  | 0,_,U,_,_ => pureOut U
  | r+1,P,U,w,B =>
    if h : P.Nonempty then
      let z := batch G cmp L P U w B
      record (U,B,z.2) (follow (random (demand P h)) fun j =>
        let f := Program.metric G (z.1.1 j.val) j.val.1
        follow (random (sampler (z.1.1 j.val) f)) fun t =>
          traverse r (P.erase j.val) (U \ hit U (z.1.1 j.val) f t) z.1.1 z.1.2)
    else pureOut U

theorem traverse_spec {B : ℚ} (test : Test cmp ρ) (v : OK G P U (real w) B) (hb : (0:ℝ) ≤ B)
    (h : Ready L r B w) :
    Faithful (Good G L) (traverse G cmp L r P U w B) (loop G cmp r P U w B) r := by
  induction r generalizing P U w B with
  | zero => exact pure_ok _ _
  | succ r ih =>
    rw [traverse,loop]
    by_cases live : P.Nonempty
    · simp only [live,↓reduceDIte,batch_eq,Maker.draw]
      apply Faithful.add
      · let e := update G cmp P U w B
        have pick : Update G ρ P U (real w) B (real e.1) e.2 := update_spec test v hb
        obtain ⟨v',b'⟩ := pick.valid v hb
        apply toss
        intro j
        apply toss
        intro t
        exact ih (v'.shrink (erase_subset _ _) sdiff_subset) b' (h.step G cmp P U)
      refine ⟨P,w,log_length G cmp L P U w B,?_,h.bound,batch_valid G cmp L P U w B v hb h⟩
      simp only [log_eq,table,List.map_map,Function.comp_def]
    simp only [live,↓reduceDIte]
    exact pure_ok _ _

def pass : Journal (Frame V L) (Finset V) :=
  let P := initial G L
  traverse G cmp L P.card P univ (fun _ _ => 1/L) (1/L)

theorem pass_spec (test : Test cmp ρ) (hl : 0 < L) :
    Faithful (Good G L) (pass G cmp L) (tree G cmp L) (Fintype.card V^2) := by
  have he : real (fun _ _ : _ => (1:ℚ)/L : Family V) = w0 (L:ℝ) := by
    funext j x; simp [real,lift,w0]
  have v : OK G (initial G L) univ (real (fun _ _ => (1:ℚ)/L)) (((1:ℚ)/L:ℚ):ℝ) := by
    rw [he,initial_eq G hl,Rat.cast_div,Rat.cast_one]
    exact Adaptive.start (by positivity)
  have e := traverse_spec G cmp L test v (by positivity) (begin_ready (initial G L) L)
  exact ⟨e.same,fun t => (e.bound t).trans (card_bound _),e.valid⟩
end Directed.Emit
