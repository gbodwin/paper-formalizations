import VFTEmulators.FanLimbs
namespace VFTEmulators.Gadget
open Finset N FilterFan
open scoped Classical ENNReal
noncomputable section
variable {m p : ℕ} (J : Net m) (R : Finset (Coin (N m p)))

def last (m p : ℕ) := s((u : N m p),v)
def palette (A : Fin m → Prop) : N m p → Side
 | .u => .start | .v => .finish | .x i => if A i then .active else .inactive
 | .a _ => .row | .y _ => .col | _ => .pillar
def legal (A : Fin m → Prop) (b c : N m p) :=
  palette A b = palette A c ∨
    (allowed (palette A b) (palette A c) || allowed (palette A c) (palette A b)) = true
def chord (q : Coin (N m p)) := ∀ A : Fin m → Prop, q.1 ∉ ({w,z} : Finset _) →
  q.2.1 ∉ ({w,z} : Finset _) → (∀ i j, link q = s(x i,y j) → ¬ A i) → legal A q.1 q.2.1
structure Good : Prop where
  small : 100*R.card ≤ m
  chords : ∀ q ∈ R, chord q
  clear : ∀ q ∈ R, ∀ i j, link q = s(x i,y j) → (∀ e ∈ legs q, block J e < 7) ∧ free J R (x i)
def active (i : Fin m) := s(x i,u) ∈ span J R
set_option maxHeartbeats 1500000 in
theorem phys (A : Fin m → Prop) (b c : N m p) (hb : b ∉ ({w,z} : Finset _))
    (hc : c ∉ ({w,z} : Finset _)) (adj : Adj (input J p) b c) :
    (physical (palette A b) (palette A c) || physical (palette A c) (palette A b)) = true := by
  have pos := (mem J b c).mp adj.2
  cases b <;> cases c <;> simp [tag,palette,physical] at hb hc pos ⊢ <;> split_ifs <;> decide

set_option maxHeartbeats 1500000 in
theorem installed (b c : N m p) (hb : b ∉ ({w,z} : Finset _)) (hc : c ∉ ({w,z} : Finset _))
    (a : s(b,c) ∈ prior J R (last m p)) : legal (active J R) b c := by
  have pos := (old J R a).1
  obtain ⟨g,lt⟩ := (prior_mem J R).mp a
  have ne : s(b,c) ≠ last m p := fun e => lt.ne (congrArg _ e)
  cases b <;> cases c <;> simp [tag,legal,palette,allowed,last] at hb hc pos ne ⊢ <;>
    split_ifs <;> simp_all [active,Sym2.eq_swap (a := u)]

theorem finish (ok : Good J R) : Force J R u v {w,z} := by
  refine whole_test (palette (active J R)) rfl rfl (cheap J) (phys J _) ?_
    (by simp) (by simp) (by simp) (ENNReal.div_mul_cancel (by norm_num) (by norm_num))
  intro b c hb hc e
  rcases mem_union.mp e.2 with g|g
  · exact installed J R b c hb hc g
  obtain ⟨q,mq,eq⟩ := mem_image.mp g
  obtain ⟨hq,sub⟩ := mem_filter.mp mq
  have clean : ∀ i j, link q = s(x i,y j) → ¬ active J R i := by
    intro i j h
    obtain ⟨lt,f⟩ := ok.clear q hq i j h
    apply drop J R i j f
    apply mem_union_right
    refine mem_image.mpr ⟨q,mem_filter.mpr ⟨hq,?_⟩,h⟩
    intro a ha
    exact (prior_mem J R).mpr ⟨((prior_mem J R).mp (sub ha)).1, sooner J (lt a ha)⟩
  unfold link at eq
  rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ok.chords q hq _ hb hc clean
  have h := ok.chords q hq _ hc hb clean
  simpa only [legal,eq_comm, Bool.or_comm] using h

end
end VFTEmulators.Gadget
