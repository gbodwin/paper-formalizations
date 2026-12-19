import OnlineReachabilityPreservers.QuillFresh

/-! An incidence on either side of any comparison in the bridge.
A witness can use an internal arc, without a designated corner. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Reef
open Finset Corner Quill
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p k q B d : ℕ} {rows : Family n p} {S T : Finset (Point n p)}
  {e : Point n p} {f : Palette n p q} {b : Bridge (Before rows) d}

def Uses (e : Point n p) (b : Bridge (Before rows) d) : Prop :=
  ∀ U, InSet U b → e ∈ U

theorem Uses.both (h : Uses e b) : e.1 ∈ labels b ∧ e.2 ∈ vertices b := by
  have v (i) : b.vertex i ∈ vertices b := mem_image_of_mem _ (mem_univ _)
  have a (i) : b.arc i ∈ labels b := mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))
  have r : b.river ∈ labels b := mem_insert_self ..
  exact mem_product.mp (h (labels b ×ˢ vertices b) ⟨mem_product.mpr ⟨r,v _⟩,
    mem_product.mpr ⟨r,v _⟩,fun i => ⟨mem_product.mpr ⟨a _,v _⟩,mem_product.mpr ⟨a _,v _⟩⟩⟩)

theorem erase_of_unused (on : InSet S b) (no : ¬ Uses e b) : InSet (S.erase e) b := by
  unfold Uses at no
  push Not at no
  obtain ⟨U,h,off⟩ := no
  have add (x : Point n p) (a : x ∈ S) (u : x ∈ U) : x ∈ S.erase e :=
    mem_erase.mpr ⟨fun eq => off (eq ▸ u),a⟩
  exact ⟨add _ on.1 h.1,add _ on.2.1 h.2.1,fun i =>
    ⟨add _ (on.2.2 i).1 (h.2.2 i).1,add _ (on.2.2 i).2 (h.2.2 i).2⟩⟩

def Answer (rows : Family n p) (k : ℕ) (S : Finset (Point n p))
    (e : Point n p) (R : Mask n p) : Prop :=
  ∃ d, d+2 ≤ k ∧ ∃ b : Bridge (Before rows) d, InSet S b ∧ Uses e b ∧
    labels b ⊆ R.1 ∧ vertices b ⊆ R.2

noncomputable def good (rows : Family n p) (k q : ℕ) (S : Finset (Point n p))
    (e : Point n p) : Finset (Palette n p q) :=
  univ.filter fun f => Answer rows k S e (boxOf e f)

theorem visible [NeZero q] {c : Fin q} (sub : T ⊆ S)
    (same : ∀ x ∈ T, f.1 x.1 - f.2 x.2 = c) (lim : d+2 ≤ k)
    (on : InSet T b) (use : Uses e b) : f ∈ good rows k q S e := by
  obtain ⟨left,right⟩ := constant (f:=f.1) (g:=f.2) same on
  refine mem_filter.mpr ⟨mem_univ _,d,lim,b,on.mono sub,use,?_,?_⟩
  · exact fun _ m => mem_filter.mpr ⟨mem_univ _,(left _ m).trans (left _ use.both.1).symm⟩
  · exact fun _ m => mem_filter.mpr ⟨mem_univ _,(right _ m).trans (right _ use.both.2).symm⟩

end OnlineReachabilityPreservers.Comparison.Reef
