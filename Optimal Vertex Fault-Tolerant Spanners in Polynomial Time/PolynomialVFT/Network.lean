import PolynomialVFT.Correspondence
noncomputable section
namespace PolynomialVFT
open SimpleGraph Finset VFTSpanners
open scoped ENNReal
attribute [local instance] Classical.propDecidable
variable {V : Type} [DecidableEq V]

open Relation
abbrev Node (V : Type) := V × ℕ
abbrev Arc (V : Type) := Node V × Node V

def ends (e : Sym2 V) : V × V :=
  Classical.choose (show ∃ p : V × V, s(p.1,p.2) = e from
    Sym2.ind (fun a b => ⟨(a,b),rfl⟩) e)

omit [DecidableEq V] in
theorem label (e : Sym2 V) : s((ends e).1,(ends e).2) = e :=
  Classical.choose_spec (show ∃ p : V × V, s(p.1,p.2) = e from
    Sym2.ind (fun a b => ⟨(a,b),rfl⟩) e)

def nodes (S : Finset V) (t : ℕ) := S ×ˢ range (t+1)

def arcs (S : Finset V) (t : ℕ) (E : Labels V) :=
  ((nodes S t) ×ˢ (nodes S t)).filter fun a =>
    a.2.2 = a.1.2 + 1 ∧ (a.1.1 = a.2.1 ∨ s(a.1.1,a.2.1) ∈ E)

def vertical (S : Finset V) (t : ℕ) : Finset (Arc V) :=
  (S ×ˢ range t).image fun z => (z,(z.1,z.2+1))

def copies (t : ℕ) (u v : V) : Finset (Arc V) :=
  (range t).image fun j => ((u,j),(v,j+1))

def additions (S : Finset V) (t : ℕ) (e : Sym2 V) : Finset (Arc V) :=
  if e.toFinset ⊆ S then
    copies t (ends e).1 (ends e).2 ∪ copies t (ends e).2 (ends e).1
  else ∅

theorem mem_arc (S : Finset V) (t : ℕ) (E : Labels V) (u v : V) (i j : ℕ) :
    ((u,i),(v,j)) ∈ arcs S t E ↔
    u ∈ S ∧ v ∈ S ∧ i < t ∧ j = i+1 ∧ (u = v ∨ s(u,v) ∈ E) := by
  simp only [arcs,nodes,mem_filter,mem_product,mem_range]
  grind

theorem network_start (S : Finset V) (t : ℕ) :
    arcs S t ∅ = vertical S t := by
  ext ⟨⟨u,i⟩,v,j⟩
  simp [mem_arc,vertical]
  grind

theorem mem_copies (t i j : ℕ) (u v a b : V) :
    ((a,i),(b,j)) ∈ copies t u v ↔ a = u ∧ b = v ∧ i < t ∧ j = i+1 := by
  simp [copies]
  grind

theorem network_push (S : Finset V) (t : ℕ) (E : Labels V) (e : Sym2 V) :
    arcs S t (insert e E) = arcs S t E ∪ additions S t e := by
  ext ⟨⟨u,i⟩,v,j⟩
  rw [mem_arc,mem_union,mem_arc]
  unfold additions
  generalize hz : ends e = z
  have he : s(z.1,z.2) = e := hz ▸ label e
  rw [← he]
  simp only [Sym2.toFinset_mk_eq,insert_subset_iff,singleton_subset_iff,mem_insert,Sym2.eq_iff]
  split <;> simp only [mem_union,mem_copies,notMem_empty] <;> grind

theorem additions_size (S : Finset V) (t : ℕ) (e : Sym2 V) :
    (additions S t e).card ≤ if e.toFinset ⊆ S then 2*t else 0 := by
  unfold additions
  split
  · apply le_trans (card_union_le _ _)
    unfold copies
    exact (Nat.add_le_add card_image_le card_image_le).trans (by simp; omega)
  · simp

theorem all_inside (S : Finset V) (t : ℕ) (E : Labels V) :
    arcs S t E ⊆ nodes S t ×ˢ nodes S t := filter_subset _ _

omit [DecidableEq V] in
theorem endpoint {S : Finset V} {G : SimpleGraph V} {u v : V} {d : ℕ} (h : Layer G S d u v) :
    u ∈ S := by
  obtain ⟨p,hp,_⟩ := layers.mp h
  exact hp u p.start_mem_support

def connected (A : Finset (Arc V)) := ReflTransGen (fun x y => (x,y) ∈ A)

theorem route {S : Finset V} {E : Labels V} {t i d : ℕ} {u v : V} (hd : i+d=t)
    (h : Layer (edgeGraph E) S d u v) : connected (arcs S t E) (u,i) (v,t) := by
  induction h generalizing i with
  | zero _ =>
    simp only [add_zero] at hd
    subst i
    exact .refl
  | wait h ih =>
    refine .head ((mem_arc _ _ _ _ _ _ _).mpr
      ⟨endpoint h,endpoint h,by omega,rfl,Or.inl rfl⟩) (ih (by omega))
  | step hu ha h ih =>
    refine .head ((mem_arc _ _ _ _ _ _ _).mpr
      ⟨hu,endpoint h,by omega,rfl,Or.inr ?_⟩) (ih (by omega))
    exact ((mem_edgeGraph _ _).mp ((mem_edgeSet _).mpr ha)).1

theorem project {S : Finset V} {E : Labels V} {t i d : ℕ} {u v : V} (hd : i+d=t)
    (hu : u ∈ S) (h : connected (arcs S t E) (u,i) (v,t)) :
    Layer (edgeGraph E) S d u v := by
  induction d generalizing i u with
  | zero =>
    rcases ReflTransGen.cases_head h with he | ⟨⟨a,j⟩,ha,_⟩
    · have hh := (Prod.mk.inj he).1
      subst v
      exact .zero hu
    · have hlt := ((mem_arc _ _ _ _ _ _ _).mp ha).2.2.1
      omega
  | succ d ih =>
    rcases ReflTransGen.cases_head h with he | ⟨⟨a,j⟩,ha,hb⟩
    · have hh := (Prod.mk.inj he).2
      omega
    obtain ⟨_,ha,_,hj,hr⟩ := (mem_arc _ _ _ _ _ _ _).mp ha
    have hh := ih (by omega) ha hb
    by_cases he : u = a
    · subst a
      exact .wait hh
    · exact .step hu ((mem_edgeSet _).mp ((mem_edgeGraph _ _).mpr
        ⟨hr.resolve_left he,by simpa⟩)) hh
end PolynomialVFT
