import VFTEmulators.Cases
import Mathlib.Data.Finset.Max

namespace VFTEmulators
open Finset
open scoped ENNReal
noncomputable section

variable {V : Type*} [DecidableEq V]

theorem cheapest (C : Finset V) (w : V → ℝ≥0∞) (d : ℕ) :
    ∃ S ⊆ C, S.card = min d C.card ∧
      ∀ x ∈ S, ∀ y ∈ C, y ∉ S → w x ≤ w y := by
  induction d generalizing C with
  | zero => exact ⟨∅,empty_subset _,by simp,by simp⟩
  | succ d ih =>
    by_cases h : C.Nonempty
    · obtain ⟨a,ha,hw⟩ := C.exists_min_image w h
      obtain ⟨S,sub,card,low⟩ := ih (C.erase a)
      have na : a ∉ S := fun he => (mem_erase.mp (sub he)).1 rfl
      refine ⟨insert a S,insert_subset ha (sub.trans (erase_subset ..)),?_,?_⟩
      · rw [card_insert_of_notMem na,card,card_erase_of_mem ha]
        have := card_pos.mpr h
        omega
      · intro x hx y hy hn
        rcases mem_insert.mp hx with rfl | hx
        · exact hw _ hy
        exact low x hx y (mem_erase.mpr ⟨fun he => hn (mem_insert.mpr (.inl he)),hy⟩)
          (fun e => hn (mem_insert.mpr (.inr e)))
    · rw [not_nonempty_iff_eq_empty.mp h]
      exact ⟨∅,Subset.rfl,by simp,by simp⟩

variable [Fintype V] {G : Graph V} {W : Sym2 V → ℝ≥0∞} {s f b r : ℕ} {F : Finset V}
  {x y u v : V}
local notation "N" => Fintype.card V

def low (G : Graph V) (W : Sym2 V → ℝ≥0∞) (d : ℕ) (x : V) :=
  (cheapest (nbr G x) (undirected W x) d).choose

def scaffold (G : Graph V) (W : Sym2 V → ℝ≥0∞) (d : ℕ) : Graph V :=
  univ.biUnion fun x => (low G W d x).image fun y => s(x,y)

def weighted (G : Graph V) (W : Sym2 V → ℝ≥0∞) (d : ℕ) (w : Tape (V × V) b r) :=
  scaffold G W d ∪ sampled w

def boxes (G : Graph V) (W : Sym2 V → ℝ≥0∞) (d : ℕ) (i : Index V f) :=
  (low G W d i.2.1 \ decode i.1) ×ˢ (low G W d i.2.2 \ decode i.1)

theorem many (e : Adj G x y) (h : y ∉ low G W (s+f) x) (hc : F.card ≤ f) :
    s ≤ (low G W (s+f) x \ F).card := by
  have a := (cheapest (nbr G x) (undirected W x) (s+f)).choose_spec
  have lt : (low G W (s+f) x).card < (nbr G x).card :=
    card_lt_card ((ssubset_iff_of_subset a.1).mpr ⟨y,mem_nbr.mpr e,h⟩)
  have eq : (low G W (s+f) x).card = min (s+f) (nbr G x).card := a.2.1
  apply le_trans _ (le_card_sdiff _ _)
  omega

theorem kept {d : ℕ} (h : u ∈ low G W d x) (w : Tape (V × V) b r) :
    Adj G x u ∧ Adj (weighted G W d w) x u := by
  have a := (cheapest (nbr G x) (undirected W x) d).choose_spec
  have g := mem_nbr.mp (a.1 h)
  exact ⟨g,g.1,mem_union.mpr (.inl (mem_biUnion.mpr
    ⟨x,mem_univ _,mem_image.mpr ⟨u,h,rfl⟩⟩))⟩

theorem cheap {d : ℕ} (e : Adj G x y) (h : y ∉ low G W d x) (hu : u ∈ low G W d x) :
    W s(x,u) ≤ W s(x,y) :=
  (cheapest (nbr G x) (undirected W x) d).choose_spec.2.2 u hu y (mem_nbr.mpr e) h

omit [Fintype V] [DecidableEq V] in
theorem detour5 {H : Graph V} (W : Sym2 V → ℝ≥0∞)
    (hx : x ∉ F) (hy : y ∉ F) (hu : u ∉ F) (hv : v ∉ F)
    (e : Adj G x y) (a : Adj G x u) (b : Adj G y v)
    (a' : Adj H x u) (b' : Adj H y v) (link : u = v ∨ Adj H u v)
    (ha : W s(x,u) ≤ W s(x,y)) (hb : W s(y,v) ≤ W s(x,y)) :
    cost G H (undirected W) F x y ≤ 5 * W s(x,y) := by
  let D := dist G (undirected W) F
  let c := W s(x,y)
  have xu : D x u ≤ c := (edge _ hx hu a).trans ha
  have ux : D u x ≤ c := (edge _ hu hx a.rev).trans ((congrArg W Sym2.eq_swap).le.trans ha)
  have yv : D y v ≤ c := (edge _ hy hv b).trans hb
  have vy : D v y ≤ c := (edge _ hv hy b.rev).trans ((congrArg W Sym2.eq_swap).le.trans hb)
  have xy : D x y ≤ c := edge _ hx hy e
  have h : dist H D F u v ≤ D u v := by
    rcases link with rfl | l
    · rw [self _ _ hu]; exact zero_le
    exact edge _ hu hv l
  have uv := h.trans ((tri G _ F u x v).trans (add_le_add ux
    ((tri G _ F x y v).trans (add_le_add xy yv))))
  have h1 := (edge D hx hu a').trans xu
  have h2 := (edge D hv hy b'.rev).trans vy
  refine (tri H D F x u y).trans ((add_le_add h1
    ((tri H D F u v y).trans (add_le_add uv h2))).trans_eq ?_)
  change c + ((c + (c + c)) + c) = 5 * c
  ring

theorem weighted_good (G : Graph V) (W : Sym2 V → ℝ≥0∞) (hf : 0 < f)
    (hs : N*f ≤ s^3) (w : Tape (V × V) (block N f s) r)
    (hw : w ∉ bad (block N f s) r (boxes (f := f) G W (s+f))) :
    Emulator G (weighted G W (s+f) w) (undirected W) f 5 := by
  apply of_edges (by decide)
  intro F hF x y hx hy e
  have doneEdge : Adj (weighted G W (s+f) w) x y →
      cost G (weighted G W (s+f) w) (undirected W) F x y ≤ ↑(5 : ℕ) * undirected W x y :=
    fun a => (edge _ hx hy a).trans ((edge _ hx hy e).trans
      (le_mul_of_one_le_left zero_le (by norm_num)))
  by_cases a : y ∈ low G W (s+f) x
  · exact doneEdge (kept a w).2
  by_cases b : x ∈ low G W (s+f) y
  · exact doneEdge (kept b w).2.rev
  obtain ⟨c,rfl⟩ := encodable F hF
  have hi : Fintype.card (V × V) ≤ block N f s * (boxes G W (s+f) (c,x,y)).card := by
    rw [Fintype.card_prod,boxes,card_product]
    exact (enough hf (show N*f ≤ s*(s*s) by simpa [pow_succ',pow_two] using hs)).trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul (many e a hF) (many e.rev b hF)))
  obtain ⟨i,hit⟩ := hits hw _ hi
  obtain ⟨h1,h2⟩ := mem_product.mp hit
  obtain ⟨h1,hu⟩ := mem_sdiff.mp h1
  obtain ⟨h2,hv⟩ := mem_sdiff.mp h2
  have link : (w i).1 = (w i).2 ∨ Adj (weighted G W (s+f) w) (w i).1 (w i).2 := by
    by_cases hl : (w i).1 = (w i).2
    · exact .inl hl
    exact .inr ⟨hl, mem_union.mpr (.inr (mem_image.mpr
      ⟨i,mem_filter.mpr ⟨mem_univ _,hl⟩,rfl⟩))⟩
  rw [Nat.cast_ofNat]
  exact detour5 W hx hy hu hv e (kept h1 w).1 (kept h2 w).1 (kept h1 w).2 (kept h2 w).2
    link (cheap e a h1) ((cheap e.rev b h2).trans_eq (congrArg W Sym2.eq_swap))

end
end VFTEmulators
