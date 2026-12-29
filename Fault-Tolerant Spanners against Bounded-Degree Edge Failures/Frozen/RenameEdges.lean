prelude
import Patterns
namespace Sharp
open JointCover LocalGraph TraceBound
variable {n r b : Nat} {l : List (E n)} {s : List (V n)} {F : V n → V r}

def rename (F : V n → V r) (e : E n) := key (F e.1) (F e.2)
def inj (s : List (V n)) (F : V n → V r) := ∀ x ∈ s, ∀ y ∈ s, F x = F y → x = y

structure Prefix (s : List (V n)) (l : List (E n)) : Prop where
  nd : s.Nodup
  valid : ∀ e ∈ l, e.1 ∈ s ∧ e.2 ∈ s ∧ e.1 ≠ e.2 ∧ key e.1 e.2 = e
  tree : ∃ a : List (E n), a.Nodup ∧ a ⊆ l ∧ a.length+1 = s.length

theorem Prefix.clean (p : Prefix s l) : clean l := fun _ h => (p.valid _ h).2.2.1

theorem key_self (x y : V n) : key (key x y).1 (key x y).2 = key x y := by
  have h (e : E n) (he : key x y = e) : key e.1 e.2 = key x y := by
    rcases orient x y with h|h <;> rw [← he] <;> conv => lhs; rw [h]
    · exact commute _ _
  exact h _ rfl

theorem rename_key (F : V n → V r) (x y : V n) :
    rename F (key x y) = key (F x) (F y) := by
  unfold rename
  rcases orient x y with h|h <;> rw [h]
  · exact commute _ _

theorem next {x z : V n} (p : Prefix s l) (hx : x ∈ s) (hz : z ∈ s) (ne : x ≠ z) :
    ∀ e ∈ key x z :: l, e.1 ∈ s ∧ e.2 ∈ s ∧ e.1 ≠ e.2 ∧ key e.1 e.2 = e := by
  intro e he
  rcases List.mem_cons.mp he with rfl|he
  · refine ⟨?_,?_,?_,key_self x z⟩ <;>
      rcases orient x z with h|h <;> rw [h] <;> first | exact hx | exact hz | exact ne | exact Ne.symm ne
  · exact p.valid e he

def add (x z : V n) (l : List (E n)) := if x = z then l else key x z::l

theorem old {x z : V n} (p : Prefix s l) (hx : x ∈ s) (hz : z ∈ s) :
    Prefix s (add x z l) := by
  unfold add;split
  · exact p
  next hn =>
    obtain ⟨a,hd,hs,hl⟩ := p.tree
    exact ⟨p.nd,next p hx hz hn,a,hd,fun _ he => .tail _ (hs he),hl⟩

theorem fresh {x z : V n} (p : Prefix s l) (hx : x ∈ s) (hz : z ∉ s) :
    Prefix (z::s) (add x z l) := by
  have ne : x ≠ z := fun he => hz (he ▸ hx)
  rw [add,ite_eq_right ne]
  have nd := List.nodup_cons.mpr ⟨hz,p.nd⟩
  obtain ⟨a,hd,hs,hl⟩ := p.tree
  have he : key x z ∉ a := by
    intro h
    obtain ⟨h₁,h₂,_⟩ := p.valid _ (hs h)
    rcases orient x z with hh|hh
    · rw [hh] at h₂;exact hz h₂
    · rw [hh] at h₁;exact hz h₁
  refine ⟨nd,?_,key x z::a,List.nodup_cons.mpr ⟨he,hd⟩,List.cons_subset_cons _ hs,by simp [hl]⟩
  intro e h
  rcases List.mem_cons.mp h with rfl|h
  · have hx' : x ∈ z::s := .tail _ hx
    have hz' : z ∈ z::s := .head _
    refine ⟨?_,?_,?_,key_self x z⟩ <;>
      rcases orient x z with h|h <;> rw [h] <;> first | exact hx' | exact hz' | exact ne | exact Ne.symm ne
  · obtain ⟨a',b',t⟩ := p.valid e h
    exact ⟨.tail _ a',.tail _ b',t⟩
theorem inject (p : Prefix s l) (i : inj s F) {a c : E n} (ha : a ∈ l) (hc : c ∈ l)
    (h : rename F a = rename F c) : a = c := by
  obtain ⟨x,y,_,e⟩ := p.valid a ha
  obtain ⟨u,v,_,g⟩ := p.valid c hc
  rcases sides h with h|h
  · exact Prod.ext (i _ x _ u h.1) (i _ y _ v h.2)
  · exact e.symm.trans (by rw [i _ x _ v h.1,i _ y _ u h.2,commute,g])

theorem preserves (p : Prefix s l) (i : inj s F) (h : live l) :
    clean (l.map (rename F)) ∧ live (l.map (rename F)) := by
  constructor
  · intro e he
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    obtain ⟨x,y,ne,_⟩ := p.valid _ ha
    have hn : F a.1 ≠ F a.2 := fun he => ne (i _ x _ y he)
    unfold rename
    rcases orient (F a.1) (F a.2) with hh|hh <;> rw [hh] <;> first | exact hn | exact Ne.symm hn
  · intro e he
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    have eq : freq (rename F a) (l.map (rename F)) = freq a l := by
      rw [freq,Fabric.mapMass]
      apply Host.list_congr
      intro c hc
      by_cases he : c = a
      · simp [he,hit]
      · simp [hit,he,show rename F c ≠ rename F a from fun h => he (inject p i hc ha h)]
    rw [eq];exact h _ ha

theorem price (hb : 0 < b) (p : Prefix s l) (i : inj s F) {k : Nat} (hk : l.length ≤ k) :
    (avg b l).natAbs * (b^s.length*(samples r 3).length) ≤
      (avg 3 (l.map (rename F))).natAbs * ((samples n b).length*b^k*2^s.length*b) := by
  by_cases hz : avg b l = 0
  · simp [hz]
  obtain ⟨a,hd,hs,hl⟩ := p.tree
  have h := (TraceBound.charge hb hd (fun e he => ⟨hs he,p.clean _ (hs he)⟩) hz).2
  have ht := Nat.le_trans h (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb hk)))
  have hd' := preserves p i (survives hb p.clean hz)
  have hh := Nat.mul_le_mul (full hd'.1 hd'.2) (Nat.mul_le_mul_right b ht)
  rw [← hl,Nat.pow_succ b,Nat.pow_succ 2]
  apply Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans hh _)
  apply Nat.mul_le_mul_left
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by decide : 0 < 2)))
end Sharp
