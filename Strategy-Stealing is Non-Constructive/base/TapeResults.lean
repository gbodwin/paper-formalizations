import SingleTape
import CompleteHex

namespace Steal.Single
open Code Code.Readback Code.Tapes
/-- The oracle receives the output track beginning at the final head position.
    All permitted answers must give the right decision by the first bit. -/
def Hard (P : Search) :=
  ∀ L, PSPACE L → ∃ n, ∃ m : Machine (Cell n), ∃ t : Poly, ∀ x, ∃ query,
    Writes m x query (t.atN x.length) ∧ Stream.valid P query ∧
    (∃ r, Stream.accepts P query r) ∧
    ∀ r, Stream.accepts P query r → (r.headD false = true ↔ L x)

theorem transfer {P : Search} (f : Faithful P) (h : SearchHard P) : Hard P := by
  intro L u
  obtain ⟨M,t,p,_,e⟩ := h L u
  refine ⟨tracks p,compiler M p,budget t p,?_⟩
  intro x
  obtain ⟨a,q,z,c,_,⟨y,r⟩,d⟩ := e x
  have w := simulation p z
  rw [c] at w
  refine ⟨_,w,⟨q,rfl⟩,⟨_,(Stream.agrees f q y).mpr r⟩,?_⟩
  rintro _ ⟨q',v,k,rfl,j⟩
  exact (answerBit v).trans (d v ((f q' q k v).mp j))

theorem theorem15 (reisch : Reisch22) :
    (Hard SMMMove ∧ Storage.smmBits) ∧ (Hard General.problem ∧ General.Upper) := by
  obtain ⟨⟨f,b,c⟩,g,h,d⟩ := hardness15 Hex.Parity.crossing reisch
  exact ⟨⟨transfer f ((equivalent _).mp b),c⟩,transfer g ((equivalent _).mp h),d⟩

theorem theorem18 (grier : Grier27) : Hard MPMove ∧ Storage.mpBits := by
  obtain ⟨f,h,d⟩ := hardness18 grier
  exact ⟨transfer f ((equivalent _).mp h),d⟩
end Steal.Single
