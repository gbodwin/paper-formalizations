import PartialEFT.Peaks
import Mathlib.Data.Fintype.Prod

namespace PartialEFT.Graph
open Finset
variable {V E : Type} [LinearOrder E] {G : Graph V E} {H : Finset E}
  {B : Finset (E × E)} {s t : V} {p a b : List E} {e : E} {k f j : ℕ}

def Covered {X : Type} (P : X → Prop) (n : ℕ) := ∃ S : Finset X, S.card ≤ n ∧ ∀ x, P x → x ∈ S

theorem cover_union {I X : Type} {P : X → Prop} (S : Finset I) (Q : I → X → Prop)
    (n : ℕ) (h : ∀ i ∈ S, Covered (Q i) n) (sub : ∀ x, P x → ∃ i ∈ S, Q i x) :
    Covered P (S.card*n) := by
  classical
  have all : ∀ i, ∃ T : Finset X, T.card ≤ n ∧ (i ∈ S → ∀ x, Q i x → x ∈ T) := by
    intro i
    by_cases a : i ∈ S
    · obtain ⟨T,b,c⟩ := h i a
      exact ⟨T,b,fun _ => c⟩
    · exact ⟨∅,by simp,fun b => (a b).elim⟩
  choose T b c using all
  refine ⟨S.biUnion T,union_bound _ _ _ (fun i _ => b i),fun x hx => ?_⟩
  obtain ⟨i,hi,a⟩ := sub x hx
  exact mem_biUnion.mpr ⟨i,hi,c i hi x a⟩

theorem Covered.mono {X : Type} {P : X → Prop} {m n : ℕ}
    (h : Covered P m) (le : m ≤ n) : Covered P n := by
  obtain ⟨S,a,b⟩ := h
  exact ⟨S,a.trans le,b⟩

def Paths (G : Graph V E) (H : Finset E) (B : Finset (E × E))
    (s t : V) (j : ℕ) (p : List E) := G.Good H B s t p ∧ p.length = j

def Parts (G : Graph V E) (H : Finset E) (B : Finset (E × E))
    (s t : V) (j : ℕ) (z : E × ℕ × Bool) (p : List E) : Prop :=
  let e := z.1
  let i := z.2.1
  let u := if z.2.2 then G.left e else G.right e
  let v := if z.2.2 then G.right e else G.left e
  i % 2 = 1 ∧ ∃ a b, p = a ++ e :: b ∧ G.Paths H B s u i a ∧ G.Paths H B v t (j-i-1) b

def P (k f : ℕ) := (k*f+1) * (k * 2)

theorem tiny (G : Graph V E) (H : Finset E) (B : Finset (E × E)) (s t : V)
    (h : j ≤ 1) : Covered (G.Paths H B s t j) 1 := by
  by_cases z : ∃ p, G.Paths H B s t j p
  · obtain ⟨p,u,l⟩ := z
    refine ⟨{p},by simp, fun q ⟨v,m⟩ => mem_singleton.mpr ?_⟩
    by_cases a : j = 0
    · simp [a] at l m
      exact m.trans l.symm
    have one : j = 1 := by omega
    obtain ⟨d,rfl⟩ := List.length_eq_one_iff.mp (l.trans one)
    obtain ⟨e,rfl⟩ := List.length_eq_one_iff.mp (m.trans one)
    cases u.walk with
    | cons i j =>
      cases j
      cases v.walk with
      | cons r w =>
        cases w
        rw [r.unique i]
  · exact ⟨∅,by simp,fun p hp => (z ⟨p,hp⟩).elim⟩

/-- Lemma 4.6. The index also records which way the maximum was traversed. -/
theorem lemma46 (strong : G.Strong H B (2*k)) (loc : Local H B f) (s t : V)
    (le : j ≤ k) : Covered (G.Paths H B s t j) (P k f ^ (j/2)) := by
  classical
  induction j using Nat.strong_induction_on generalizing s t with
  | h j ih =>
    by_cases small : j ≤ 1
    · simpa [show j / 2 = 0 by omega] using tiny G H B s t small
    obtain ⟨M,bound,cover⟩ := lemma45 strong loc s t
    let I := M ×ˢ (range j ×ˢ (univ : Finset Bool))
    have size : I.card ≤ P k f := by
      simp only [I,card_product,card_range,card_univ,Fintype.card_bool,P]
      exact Nat.mul_le_mul bound (Nat.mul_le_mul_right _ le)
    have dec : ∀ p, G.Paths H B s t j p → ∃ z ∈ I, G.Parts H B s t j z p := by
      rintro p ⟨h,len⟩
      obtain ⟨e,m⟩ := peak_exists (p := p) (by rintro rfl; simp at len; omega)
      have he := cover e ⟨p,h.walk,h.edges,h.trail,h.free,len.le.trans le,m⟩
      obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp m.1
      have odd := m.odd h.alt (by omega)
      obtain ⟨u,v,l,x,y⟩ := h.parts odd
      simp only [List.length_append,List.length_cons] at len
      have ha : a.length < j := by omega
      have hb : b.length = j-a.length-1 := by omega
      rcases l with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨(e,a.length,true),by simp [I,he,ha],odd,a,b,rfl,⟨x,rfl⟩,y,hb⟩
      · exact ⟨(e,a.length,false),by simp [I,he,ha],odd,a,b,rfl,⟨x,rfl⟩,y,hb⟩
    apply (cover_union I (G.Parts H B s t j) (P k f ^ (j/2-1)) ?_ dec).mono
    · apply (Nat.mul_le_mul_right _ size).trans
      rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ j/2)]
    rintro ⟨e,i,c⟩ hi
    have lt : i < j := mem_range.mp (mem_product.mp (mem_product.mp hi).2).1
    by_cases odd : i % 2 = 1
    · obtain ⟨S,bs,hs⟩ := ih i lt s (if c then G.left e else G.right e) (by omega)
      obtain ⟨T,bt,ht⟩ := ih (j-i-1) (by omega) (if c then G.right e else G.left e) t (by omega)
      refine ⟨(S ×ˢ T).image (fun z => z.1 ++ e :: z.2),card_image_le.trans ?_,?_⟩
      · rw [card_product]
        apply (Nat.mul_le_mul bs bt).trans
        rw [← pow_add, show i/2 + (j-i-1)/2 = j/2-1 by omega]
      · rintro _ ⟨_,a,b,rfl,x,y⟩
        exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨hs a x,ht b y⟩,rfl⟩
    · exact ⟨∅,by simp,fun _ a => (odd a.1).elim⟩

theorem global [Fintype V] (strong : G.Strong H B (2*k)) (loc : Local H B f) :
    Covered (fun p => ∃ s t, G.Paths H B s t k p) (Fintype.card V ^ 2 * P k f ^ (k/2)) := by
  have h := cover_union (P := fun p => ∃ s t, G.Paths H B s t k p)
    (univ : Finset (V × V)) (fun z => G.Paths H B z.1 z.2 k) (P k f ^ (k/2))
    (fun z _ => lemma46 strong loc _ _ le_rfl) (by
      rintro p ⟨s,t,h⟩
      exact ⟨(s,t),mem_univ _,h⟩)
  simpa [sq,Fintype.card_prod] using h

end PartialEFT.Graph
