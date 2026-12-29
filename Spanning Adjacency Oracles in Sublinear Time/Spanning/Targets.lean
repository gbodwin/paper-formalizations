import Spanning.HeavyRows
import Spanning.ScanFive
import Spanning.FromColor

/-! Lemmas 4.4 and 5.6. A target is always oriented away from an
assigned endpoint of degree at most twice this scale. -/
namespace Spanning
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {G : Graph V}
  {c : V → V} {m : Mode} {live : V → Bool} {L : ℕ}

def targets (G : Graph V) (m : Mode) (c : V → V) (live : V → Bool)
    (L : ℕ) (p : V × V) (v : V) :=
  (nb G v).filter fun u => live v = true ∧ live u = true ∧
    (nb G v).card ≤ 2*L ∧ m.key c v u = p

theorem bucket_miss (G : Graph V) (m : Mode) (c : V → V) (live : V → Bool)
    {L j : ℕ} (lp : 0 < L) (jp : 0 < j) (r : ℕ) :
    2^j * (rowFailures G (targets G m c live L) L r (2*r*j)).card ≤
      (Fintype.card V)^2 * (pool G (2*r*j)).card := by
  apply row_cover _ (M := 2*L) (fun _ _ => filter_subset _ _) _ (by omega) jp
  · intro a h
    calc
      _ ≤ 2*(r*a)*j := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)
      _ = _ := by ring
  · rintro _ _ ⟨u,h⟩
    exact (mem_filter.mp h).2.2.2.1

noncomputable def keptStream (w : V → Finset V) (live : V → Bool) :=
  (stream w).filter fun e => live e.1 && live e.2

theorem kept_ok {w : V → Finset V} {k : ℕ} (hw : w ∈ pool G k)
    (live : V → Bool) (e : V × V) (h : e ∈ keptStream w live) : Link G e.1 e.2 :=
  stream_ok hw e (List.mem_filter.mp h).1

def boxes (m : Mode) (A : Finset V) :=
  match m with
  | .three => univ ×ˢ A
  | .five => A ×ˢ A

omit [DecidableEq V] in
theorem key_box {x y : V} {A : Finset V} (m : Mode) (hx : c x ∈ A) (hy : c y ∈ A) :
    m.key c x y ∈ boxes m A := by
  cases m with
  | three => exact mem_product.mpr ⟨mem_univ _,hy⟩
  | five => exact mem_product.mpr ⟨hx,hy⟩

theorem dict_subset (G : Graph V) (m : Mode) (c : V → V) (A : Finset V)
    (R : Records V) (sub : R.dict ⊆ boxes m A) (es : List (V × V))
    (ok : ∀ e ∈ es, c e.1 ∈ A ∧ c e.2 ∈ A) :
    (es.foldl (record G m c) R).dict ⊆ boxes m A := by
  induction es generalizing R with
  | nil => exact sub
  | cons e es ih =>
    apply ih _ _ (fun f hf => ok f (List.mem_cons_of_mem _ hf))
    unfold record
    dsimp only
    split
    · exact sub
    · obtain ⟨a,b⟩ := ok _ (List.mem_cons_self ..)
      exact insert_subset (key_box m a b) sub

theorem boxed (G : Graph V) (m : Mode) (w : V → Finset V)
    {A : Finset V} (valid : ∀ v, live v = true → c v ∈ A) :
    (build G m c (keptStream w live)).dict ⊆ boxes m A := by
  apply dict_subset _ _ _ _ _ (empty_subset _)
  intro e he
  obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp he).2
  exact ⟨valid _ a,valid _ b⟩

end Spanning
