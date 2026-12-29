import FixedStretch.Families
import Mathlib.NumberTheory.Bertrand
import Mathlib.Algebra.Field.ZMod

namespace FixedStretch
open SimpleGraph VFTSpanners Sum
attribute [local instance] Classical.propDecidable

variable {A : Type} (R : A → A → Prop)
def incidence : SimpleGraph (A ⊕ A) where
  Adj
    | inl p, inr l => R p l
    | inr l, inl p => R p l
    | _, _ => False
  symm := ⟨by rintro (a|a) (b|b) <;> exact fun h => h⟩
  loopless := ⟨by rintro (a|a) <;> exact id⟩

def NoSquare := ∀ a b x y, R a x → R b x → R b y → R a y → a ≠ b → x = y

private theorem square_free (hs : NoSquare R) (a b c d : A ⊕ A)
    (ab : (incidence R).Adj a b) (bc : (incidence R).Adj b c)
    (cd : (incidence R).Adj c d) (da : (incidence R).Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) : False := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp only [incidence,ne_eq,Sum.inl.injEq,Sum.inr.injEq] at * <;> try contradiction
  · exact hbd (hs _ _ _ _ ab bc cd da hac)
  · exact hac (hs _ _ _ _ ab da cd bc hbd)

private theorem no_triangle (a b c : A ⊕ A)
    (ab : (incidence R).Adj a b) (bc : (incidence R).Adj b c)
    (ca : (incidence R).Adj c a) : False := by
  cases a <;> cases b <;> cases c <;> simp [incidence] at *

theorem girth_four (hs : NoSquare R) : HighGirth (incidence R) 4 := by
  intro a p hp
  have h3 := hp.three_le_length
  by_contra! h4
  cases p with
  | nil => simp at h3
  | @cons _ b _ ab q =>
    cases q with
    | nil => simp at h3
    | @cons _ c _ bc r =>
      cases r with
      | nil => simp at h3
      | @cons _ d _ cd t =>
        cases t with
        | nil => exact no_triangle R a b c ab bc cd
        | @cons _ e _ de u =>
          simp only [Walk.length_cons] at h4
          have he := Walk.eq_of_length_eq_zero (p := u) (by omega)
          subst e
          have h := (Walk.cons_isCycle_iff _ _).mp hp
          have hn := h.1
          simp only [Walk.isPath_def,Walk.support_cons,List.nodup_cons] at hn
          exact square_free R hs a b c d ab bc cd de
            (fun h => hn.2.1 (List.mem_cons_of_mem d (h ▸ u.start_mem_support)))
            (fun h => hn.1 (by simp [h]))

theorem count_incidences [Fintype A] {T : Type} [Fintype T]
    (p l : T → A) (h : ∀ i, R (p i) (l i))
    (hi : ∀ i j, p i = p j → l i = l j → i = j) :
    Fintype.card T ≤ (incidence R).edgeFinset.card := by
  let g : T → (incidence R).edgeSet :=
    fun i => ⟨s(inl (p i),inr (l i)),(mem_edgeSet _).mpr (h i)⟩
  rw [edgeFinset_card]
  apply Fintype.card_le_of_injective g
  intro i j he
  have h' := congrArg Subtype.val he
  change s(inl (p i),inr (l i)) = s(inl (p j),inr (l j)) at h'
  simp only [Sym2.eq_iff,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,and_false,or_false] at h'
  exact hi i j h'.1 h'.2

variable {F : Type} [Field F]
def lines (p l : F × F) : Prop := p.2 + l.2 = p.1*l.1

theorem affine_square : NoSquare (lines (F := F)) := by
  intro a b x y ax bx by' ay hab
  unfold lines at *
  have hd : (a.1-b.1)*(x.1-y.1) = 0 := by
    linear_combination -ax + bx - by' + ay
  rcases mul_eq_zero.mp hd with h|h
  · have he := sub_eq_zero.mp h
    rw [he] at ax
    exact (hab (Prod.ext he (add_right_cancel (ax.trans bx.symm)))).elim
  · have he := sub_eq_zero.mp h
    rw [he] at ax
    exact Prod.ext he (add_left_cancel (ax.trans ay.symm))

theorem affine_edges [Fintype F] :
    Fintype.card F ^ 3 ≤ (incidence (lines (F := F))).edgeFinset.card := by
  have h := count_incidences (lines (F := F)) (T := F × F × F)
    (fun z => (z.1,z.2.1)) (fun z => (z.2.2,z.1*z.2.2-z.2.1))
    (by intro i; simp [lines]) (by
      rintro ⟨a,b,c⟩ ⟨d,e,f⟩
      simp only [Prod.mk.injEq]
      tauto)
  simpa only [Fintype.card_prod,pow_succ,pow_zero,one_mul,mul_assoc] using h

theorem pad {W : Type} [Fintype W] (H : SimpleGraph W) (n r : ℕ)
    (hn : Fintype.card W ≤ n) (hg : HighGirth H r) :
    ∃ G : SimpleGraph (Fin n), HighGirth G r ∧ H.edgeFinset.card = G.edgeFinset.card := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := W) (β := Fin n) (by simpa using hn)
  refine ⟨H.map e,hg.map e,?_⟩
  convert (card_edgeFinset_map e H).symm using 3

/-- Lemma 4. Explicit threshold, integral lower bound and arbitrary padding. -/
theorem lemma4 (n : ℕ) (hn : 16 ≤ n) :
    ∃ G : SimpleGraph (Fin n), HighGirth G 4 ∧ n^3 ≤ 16^3 * G.edgeFinset.card^2 := by
  have hs : 4 ≤ n.sqrt := Nat.le_sqrt.mpr hn
  obtain ⟨p,hp,h1,h2⟩ := Nat.exists_prime_lt_and_le_two_mul (n.sqrt/4) (by omega)
  let : Fact p.Prime := ⟨hp⟩
  have hl : 2*(p*p) ≤ n := by
    have h : 2*p ≤ n.sqrt := by omega
    nlinarith [Nat.sqrt_le n]
  have hu : n ≤ 16*p^2 := by
    have h : n.sqrt+1 ≤ 4*p := by omega
    nlinarith [Nat.lt_succ_sqrt n]
  obtain ⟨G,hg,he⟩ := pad (incidence (lines (F := ZMod p))) n 4
    (by simpa [Fintype.card_sum,Fintype.card_prod,ZMod.card,two_mul] using hl)
    (girth_four _ affine_square)
  have hm := affine_edges (F := ZMod p)
  rw [ZMod.card,he] at hm
  exact ⟨G,hg,(Nat.pow_le_pow_left hu 3).trans ((le_of_eq
    (by ring : (16*p^2)^3 = 16^3*(p^3)^2)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm 2)))⟩

theorem girth_two : GirthFamily 2 := by
  refine ⟨16^3,by decide,fun N => ⟨max N 16,le_max_left _ _,?_⟩⟩
  exact lemma4 _ (le_max_right _ _)

theorem girth_one : GirthFamily 1 := by
  refine ⟨8,by decide,fun N => ⟨N+2,by omega,⊤,?_,?_⟩⟩
  · intro a p hp; exact hp.three_le_length
  · have he : (⊤ : SimpleGraph (Fin (N+2))).edgeFinset.card = (N+2).choose 2 := by rw [card_edgeFinset_top_eq_card_choose_two,Fintype.card_fin]
    rw [pow_one,show (1:ℕ)+1=2 from rfl]
    have he' : ∀ H : SimpleGraph (Fin (N+2)), H = ⊤ → H.edgeFinset.card = (N+2).choose 2 := by
      intro H h; subst H; convert he using 3
    rw [he' _ rfl,Nat.choose_two_right]
    rw [show N+2-1=N+1 by omega]
    have hh : (N+2)*(N+1) % 2 ≤ 1 := by omega
    nlinarith [Nat.mod_add_div ((N+2)*(N+1)) 2]

end FixedStretch
