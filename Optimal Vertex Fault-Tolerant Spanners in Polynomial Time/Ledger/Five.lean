import Ledger.Speed

noncomputable section
namespace PolynomialVFT.Ledger.Five
open SimpleGraph Finset VFTSpanners

def line : Labels (Fin 5) := {s(0,1),s(1,2),s(2,3),s(3,4)}
def chord : Sym2 (Fin 5) := s(0,4)
def cost (e : Sym2 (Fin 5)) : ℝ := if e = chord then 2 else 1

theorem steps {u v : Fin 5} (p : (edgeGraph line).Walk u v) :
    v.val ≤ u.val + p.length ∧ u.val ≤ v.val+p.length := by
  induction p with
  | nil => simp
  | @cons u v z h p ih =>
    have he := ((mem_edgeGraph _ _).mp ((mem_edgeSet _).mpr h)).1
    have ha : ∀ x y : Fin 5, s(x,y) ∈ line → y.val ≤ x.val+1 ∧ x.val ≤ y.val+1 := by
      unfold line
      decide
    have := ha _ _ he
    rw [Walk.length_cons]
    omega

/-- Four unit edges and a final edge of weight two. The weighted test skips
the chord at stretch three, while the hop test inserts it. -/
theorem different :
    (∀ e, 0 ≤ cost e) ∧ (∀ e ∈ line, cost e < cost chord) ∧
    hop 3 line chord ∧ ¬ miss cost 3 line chord univ := by
  have ht : cost chord = 2 := by simp [cost]
  refine ⟨fun e => by unfold cost;split <;> norm_num,?_,⟨subset_univ _,?_⟩,?_⟩
  · intro e he
    have hd : e ≠ chord := fun h =>
      (by unfold chord line;decide : chord ∉ line) (h ▸ he)
    rw [ht,cost,ite_eq_right hd]
    norm_num
  · rintro ⟨u,v,he,p,_,hl⟩
    have hh := steps p
    unfold chord at he
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  · have adj (x y : Fin 5) (he : s(x,y) ∈ line) (hn : x ≠ y) :
        (edgeGraph line).Adj x y :=
      (mem_edgeSet _).mp ((mem_edgeGraph _ _).mpr ⟨he,by simpa using hn⟩)
    let p : (edgeGraph line).Walk 0 4 :=
      .cons (adj 0 1 (by unfold line;decide) (by decide)) <|
      .cons (adj 1 2 (by unfold line;decide) (by decide)) <|
      .cons (adj 2 3 (by unfold line;decide) (by decide)) <|
      .cons (adj 3 4 (by unfold line;decide) (by decide)) .nil
    intro h
    apply h
    refine ⟨0,4,rfl,p,fun _ _ => mem_univ _,?_⟩
    rw [ht]
    norm_num [p, cost,chord,Sym2.eq_iff]

end PolynomialVFT.Ledger.Five
