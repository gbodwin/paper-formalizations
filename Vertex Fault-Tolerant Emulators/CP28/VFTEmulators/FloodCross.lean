import VFTEmulators.FloodRoutes
namespace VFTEmulators.Overflow
open Finset
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 800000
open Node
variable {c : Spec}
local notation "V" => Node c
local notation "D" => c.d
local notation "ff" => c.f
open VFTEmulators.Gadget (Coin legs mix draws agree bonus chooseFaults)
variable {R : Bag c} {k : K c} {j : J c} {i n : I c} {b e : Node c}

def side : V → Bool
 | u | x _ | w _ | a _ | z => false
 | _ => true
def before (b e : V) := 0 < tag b e ∧ tag b e < 10
theorem was (g : s(b,e) ∈ prior R s(u,v)) : before b e := by
  have no : s(b,e) ≠ s(u,v) := fun h => ((prior_mem R).mp g).2.ne (congrArg _ h)
  have h := old R g
  rw [pair] at h
  refine ⟨h.1,?_⟩
  by_contra! fail
  have eq : tag b e = 10 := le_antisymm h.2 fail
  cases b <;> cases e <;> simp [tag] at eq <;> first | exact no rfl | exact no Sym2.eq_swap | grind
theorem atX (h : before (x i) b) : (∃ l, b = w l) ∨ b = z ∨ b = u := by
  cases b <;> simp [before,tag] at h ⊢
theorem atU (h : before (u : V) b) : ∃ l, b = x l := by
  cases b <;> simp [before,tag] at h ⊢
theorem atW (h : before (w k) b) : (∃ l, b = x l) ∨ (∃ l, b = a l) := by
  cases b <;> simp [before,tag] at h ⊢
theorem atZ (h : before (z : V) b) : (∃ l, b = x l) ∨ b = v := by
  cases b <;> simp [before,tag] at h ⊢
theorem weakX (h : before (x i) b) (s1 : side b) : False := by
  rcases atX h with ⟨_,rfl⟩|rfl|rfl <;> contradiction
theorem weakU (h : before u b) (s1 : side b) : False := by
  obtain ⟨_,rfl⟩ := atU h;contradiction
theorem weakW (h : before (w k) b) (s1 : side b) : False := by
  rcases atW h with ⟨_,rfl⟩|⟨_,rfl⟩ <;> contradiction

variable (ok : Calm R)
include ok
theorem noU (h : s(u,e) ∈ H R s(u,v)) (s1 : side e) : False := by
  rcases connected h with g|⟨m,_,g,h1⟩|⟨m,n1,hit,g,h1,h2⟩
  · exact weakU (was g) s1
  · obtain ⟨_,rfl⟩ := atU (was g)
    exact weakX (was h1) s1
  obtain ⟨_,rfl⟩ := atU (was g)
  rcases atX (was h1) with ⟨_,rfl⟩|rfl|rfl
  · exact weakW (was h2) s1
  · rcases atZ (was h2) with ⟨_,rfl⟩|rfl
    · contradiction
    exact noMid ok (by simp [hubs]) (by simp [hubs]) (by simp [active,X]) (by simp [hubs])
      (swap3 hit)
  exact weakU (was h2) s1

theorem fromLeft (h : s(x n,e) ∈ H R s(u,v)) (s1 : side e) :
    ∃ i, e = y i ∧ 0 < count R (cross i) ∧ s(y i,x n) ∈ H R s(y i,v) := by
  rcases connected h with g|⟨m,hit,g,h1⟩|⟨m,n1,hit,g,h1,h2⟩
  · exact (weakX (was g) s1).elim
  · rcases atX (was g) with ⟨_,rfl⟩|rfl|rfl
    · exact (weakW (was h1) s1).elim
    · rcases atZ (was h1) with ⟨_,rfl⟩|rfl
      · contradiction
      rcases hit with h3|h3 <;> exact (ok.off _ (mem_union_left _ (by
        simp [Reject.shortWords,X,two,revQ])) h3).elim
    exact (weakU (was h1) s1).elim
  rcases atX (was g) with ⟨l,rfl⟩|rfl|rfl
  · rcases atW (was h1) with ⟨_,rfl⟩|⟨j,rfl⟩
    · exact (weakX (was h2) s1).elim
    have q : e = v ∨ ∃ i : I c, e = y i ∧ i.1 = j.1 := by
      have a1 := was h2
      cases e <;> simp [before,tag,side] at a1 s1 ⊢; grind
    rcases q with rfl|⟨i,rfl,eq⟩
    · exact (noEnd ok (by simp [hubs]) (by simp [hubs,As]) (by simp [hubs,Ws])
        (by simp [active,X]) (swap3 hit)).elim
    have early1 : s(x n,w l) ∈ prior R s(y i,v) :=
      (prior_mem R).mpr ⟨((prior_mem R).mp g).1,sooner (by change 1 < 9;decide)⟩
    have early2 : s(w l,a j) ∈ prior R s(y i,v) :=
      (prior_mem R).mpr ⟨((prior_mem R).mp h1).1,sooner (by change 2 < 9;decide)⟩
    have early3 : s(a j,y i) ∈ prior R s(y i,v) :=
      (prior_mem R).mpr ⟨((prior_mem R).mp h2).1,sooner (by simp [pair,tag,eq])⟩
    refine ⟨i,rfl,more (swap3 hit) (crossIn eq l n),mem_union_right _ ?_⟩
    rcases hit with h3|h3
    · exact mem_image.mpr ⟨three (x n) (w l) (a j) (y i),mem_filter.mpr
        ⟨h3,by simp [Gadget.legs,three,insert_subset_iff,early1,early2,early3]⟩,Sym2.eq_swap⟩
    refine mem_image.mpr ⟨three (y i) (a j) (w l) (x n),mem_filter.mpr ⟨h3,?_⟩,rfl⟩
    rw [Sym2.eq_swap (a := x n)] at early1
    rw [Sym2.eq_swap (a := w l)] at early2
    rw [Sym2.eq_swap (a := a j)] at early3
    simp [Gadget.legs,three,insert_subset_iff,early1,early2,early3]
  · rcases atZ (was h1) with ⟨_,rfl⟩|rfl
    · exact (weakX (was h2) s1).elim
    have q : (∃ i, e = y i) ∨ (∃ l, e = r l) := by
      have a1 := was h2
      cases e <;> simp [before,tag,side] at a1 s1 ⊢
    rcases q with ⟨i,rfl⟩|⟨l,rfl⟩
    · rcases hit with h3|h3 <;> exact (ok.off _ (mem_union_right _ (by
        simp [Reject.longWords,X,Y,three,revQ])) h3).elim
    exact (noEnd ok (by simp [hubs,Rs]) (by simp [hubs]) (by simp [hubs])
      (by simp [active,X]) (swap3 hit)).elim
  obtain ⟨_,rfl⟩ := atU (was h1)
  exact (weakX (was h2) s1).elim

end
end VFTEmulators.Overflow
