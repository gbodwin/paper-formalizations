import OnlineReachabilityPreservers.QuillJoint
import OnlineReachabilityPreservers.LiteralFullBridgeBudget

/-! Count distinct pairs of supporting label sets, omitting the root on each side. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Quill
open Finset Corner
local notation "Before" => SourceAudit.BeforeIn
variable {n p k q B i j t C M : ℕ} {rows : Family n p} {S : Finset (Point n p)}
variable {e : Point n p} {a : Role} {d l : ℕ} {T R : Mask n p}

def key (e : Point n p) (b : Bridge (Before rows) d) : Mask n p :=
  ((labels b).erase e.1, (vertices b).erase e.2)

theorem length (b : Bridge (Before rows) d) (atRoot : root a b = e) :
    width (key e b) = 2*(d+1) := by
  subst e
  have h : b.river ∉ univ.image b.arc := by
    rintro m
    obtain ⟨i,_,eq⟩ := mem_image.mp m
    exact b.river_ne_arc i eq.symm
  unfold width key
  simp only [card_erase_of_mem (corners (b := b) a).1,card_erase_of_mem (corners (b := b) a).2]
  rw [labels,vertices,card_insert_of_notMem h,card_image_of_injective _ b.distinctArcs,
    card_image_of_injective _ b.distinctVertices]
  simp only [card_univ,Fintype.card_fin]
  omega

open Classical in
noncomputable def keys (rows : Family n p) (k : ℕ) (S : Finset (Point n p))
    (e : Point n p) (a : Role) : Finset (Mask n p) :=
  univ.filter fun T => ∃ d, d+2 ≤ k ∧ ∃ b : Bridge (Before rows) d, InSet S b ∧
    root a b = e ∧ key e b = T

theorem off (m : T ∈ keys rows k S e a) : Away e T := by
  classical
  obtain ⟨_,d,_,b,_,_,rfl⟩ := mem_filter.mp m
  simp [Away,key]

theorem wide (safe : BridgeFree (Before rows) l) (m : T ∈ keys rows k S e a) :
    2*l ≤ width T := by
  classical
  obtain ⟨_,d,_,b,_,eq,rfl⟩ := mem_filter.mp m
  have bound : ¬ d+2 ≤ l := fun le => (safe le).false b
  rw [length b eq]
  omega

theorem seen (on : Joint rows k S e R) (a : Role) :
    ∃ T ∈ keys rows k S e a, T ≤ R := by
  classical
  obtain ⟨d,lim,b,ok,eq,left,right⟩ := on a
  exact ⟨_,mem_filter.mpr ⟨mem_univ _,d,lim,b,ok,eq,rfl⟩,
    (erase_subset ..).trans left,(erase_subset ..).trans right⟩

theorem number [NeZero q] (flex : Flexible rows k q S e)
    (safe : BridgeFree (Before rows) l) (a : Role) :
    q^(2*l) < 2*(keys rows k S e a).card :=
  many flex (fun _ => off) (fun _ => wide safe) (fun _ h => seen h a)

theorem fourth [NeZero q] (flex : Flexible rows k q S e)
    (two : 2 ≤ k) (free : HalfBridgeFree (Before rows) k) (a : Role) :
    q^4 < 2*(keys rows k S e a).card := by
  have h : HalfBridgeFree (Before rows) 2 := fun _ le => free (le.trans two)
  exact number flex ((halfBridgeFree_iff_full_of_le_two rows le_rfl).mp h) a

end OnlineReachabilityPreservers.Comparison.Quill
