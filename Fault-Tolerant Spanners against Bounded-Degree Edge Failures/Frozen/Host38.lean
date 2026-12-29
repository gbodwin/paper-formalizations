prelude
import Band38

namespace Band38
open LocalGraph JointCover Sample PairLaw Isolate38
variable {n b W c P Q : Nat}

def clique (n : Nat) := graph (fun _ : E n => true)
def direct (p : E n) := if p.1 = p.2 then [] else [key p.1 p.2]

theorem legal (x y : V n) : Connects id (clique n) 1 (x,y) (direct (x,y)) := by
  unfold direct
  by_cases h : x = y
  · subst y
    simp only [↓reduceIte]
    exact ⟨.stay _,Nat.zero_le _,by simp⟩
  simp only [h,↓reduceIte]
  refine ⟨?_,Nat.le_refl _,?_⟩
  · rcases orient x y with he|he
    · rw [he]; exact .step (x,y)
    · rw [he]; exact .flip (.step (y,x))
  · intro e he
    obtain rfl := List.mem_singleton.mp he
    exact exists_edge ((neighbors _ _ _).mpr ⟨Ne.symm h,rfl⟩)

theorem charge (e p : E n) :
    mass (direct p) (hit e) ≤ hit e.1 p.1 + hit e.1 p.2 := by
  unfold direct
  split
  · exact Nat.zero_le _
  rw [mcons,mnil,Nat.add_zero]
  by_cases h : key p.1 p.2 = e
  · subst e
    rcases orient p.1 p.2 with he|he <;> simp [hit,he]
  · simp [hit,h]

theorem host (hc : 2*W ≤ c) : LocalGraph.Host id id (clique n) W 1 c := by
  intro A inst g ds _ fit
  refine ⟨fun a => direct (g a), fun a _ => legal _ _,?_⟩
  intro e
  rw [mjoin]
  apply Nat.le_trans (mono (fun a _ => charge e (g a)))
  rw [mplus]
  rw [Nat.two_mul] at hc
  exact Nat.le_trans (Nat.add_le_add (fit false e.1) (fit true e.1)) hc

theorem unique {e : E n} {l : List (E n)} (hl : l.length ≤ 1) (hp : e ∈ l) :
    ∀ y ∈ l, y=e := by
  cases l with
  | nil => contradiction
  | cons a as =>
    rw [List.length_cons] at hl
    have hh := List.length_eq_zero_iff.mp (show as.length=0 by omega)
    subst as
    obtain rfl := List.mem_singleton.mp hp
    simp

theorem support_one {f : State n} {p : E n → List (E n)}
    (he : Mapped id id (clique n) f 1 c p) :
    union (clique n) f p ⊆ graph f := by
  intro e h
  obtain ⟨hc,hm⟩ := List.mem_filter.mp h
  simp only [decide_eq_true_eq] at hm
  obtain ⟨z,hz,hp⟩ := List.mem_flatMap.mp hm
  have ord := (edge_order hz).1
  have ord' := (edge_order hc).1
  obtain ⟨t,l,_⟩ := he.1 z hz
  change Trail id z.1 z.2 (p z) at t
  have ends (x : V n) (hx : x = z.1 ∨ x = z.2) : e.1=x ∨ e.2=x := by
    have ne : z.1 ≠ z.2 := fun eq => (Nat.ne_of_lt ord) (congrArg Fin.val eq)
    let side := fun a => decide (a=x)
    have ht : side z.1 ≠ side z.2 := by
      rcases hx with eq|eq <;> simp [side,eq,ne,ne.symm]
    obtain ⟨y,hy,hc⟩ := crosses_trail t ht
    rw [unique l hp y hy] at hc
    by_cases a : e.1=x
    · exact .inl a
    by_cases d : e.2=x
    · exact .inr d
    simp [crosses,side,a,d] at hc
  have eq : e=z := by
    rcases ends _ (.inl rfl) with h|h <;> rcases ends _ (.inr rfl) with k|k
    all_goals try exact Prod.ext h k
    all_goals have hh := congrArg Fin.val h; have hk := congrArg Fin.val k;omega
  exact eq.symm ▸ hz

def Works (W c : Nat) (f : State n) :=
  Fits f W ∧ ∃ p, Mapped id id (clique n) f 1 c p ∧
    ∀ x, 0 < load id (union (clique n) f p) x

theorem necessary {f : State n} (h : Works W c f) : Band W f := by
  obtain ⟨fit,p,he,deg⟩ := h
  refine ⟨fun x => ?_,fit⟩
  have sub := support_one he
  have nd : (union (clique n) f p).Nodup := (simple _).filter _
  have hp := deg x
  rw [← MinDegree.charge] at hp ⊢
  apply Nat.lt_of_lt_of_le hp
  apply List.Nodup.length_le_of_subset (nd.filter _)
  intro e hy
  obtain ⟨a,d⟩ := List.mem_filter.mp hy
  exact List.mem_filter.mpr ⟨sub a,d⟩

theorem obstruction (hw : 0 < W) (hb : b = 2^(3*(10*W))) (hn : n=10*W*b)
    (hp : P ≤ Q) (hq : 0 < Q) (hc : 2*W ≤ c) :
    LocalGraph.Host id id (clique n) W 1 c ∧ 30*W ≤ n.log2 ∧ n.log2 ≤ 40*W ∧
    count (ER n P Q) (Works W c) * 2^W ≤ (ER n P Q).length*2 := by
  obtain ⟨a,d⟩ := growth hw hb hn
  refine ⟨host hc,a,d,Nat.le_trans ?_ (allRates hw hb hn hp hq)⟩
  apply Nat.mul_le_mul_right
  apply mono
  intro f _
  by_cases h : Works W c f
  · simp [h,necessary h]
  · simp [h]
end Band38
