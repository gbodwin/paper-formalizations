import Handoff
namespace DynamicSpanners.Regroup.Link.Cycle
open Finset
variable {V : Type*} [LinearOrder V] [Fintype V]

/-- Inverse posting list, one dictionary entry per incidence. -/
def ports (g : Scene V) (e : Edge V) :=
  (range (Fintype.card V+1)).filter (fun j => e.2 ∈ g.cells e.1 j)

theorem ports_change (g : Scene V) (u : V) (p : Move V) (e : Edge V) :
    ports (act g (.cell u p)) e =
      if e=(u,p.2) ∧ p.1 < Fintype.card V+1 then flip (ports g e) p.1 else ports g e := by
  obtain ⟨v,y⟩ := e
  obtain ⟨j,x⟩ := p
  ext i
  by_cases a : v=u
  · subst v
    by_cases b : i=j
    · subst i
      simp only [ports,mem_filter,mem_range,act,run,Function.update_self,flip_mem,Prod.mk.injEq]
      split <;> simp only [flip_mem,mem_filter,mem_range] <;> grind
    · simp [ports,act,run,b];split <;> simp [flip_mem,b]
  · simp [ports,act,a]

def Narrow (m : ℕ) (g : Scene V) := ∀ e, (ports g e).card ≤ m
def Thin (m : ℕ) (s : Stack V) := Narrow m s.1 ∧ Narrow m s.2

theorem packed {s : Bank V} (h : s.ok) (K : ℕ) : Narrow 1 (s.view K) := by
  intro e
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨l,a,f⟩ := mem_image.mp (mem_filter.mp hi).2
  obtain ⟨m,b,q⟩ := mem_image.mp (mem_filter.mp hj).2
  have eq := (h e.1).2.2 _ (mem_range.mp (mem_filter.mp a).1) _
    (mem_range.mp (mem_filter.mp b).1) (f.trans q.symm)
  subst m
  exact (mem_filter.mp a).2.symm.trans (mem_filter.mp b).2

theorem grow {m : ℕ} {g : Scene V} (h : Narrow m g) (z : Op V) : Narrow (m+1) (act g z) := by
  intro e
  have base := h e
  cases z with
  | idle | arc => exact Nat.le_succ_of_le base
  | cell u p =>
    rw [ports_change]
    split
    · have sub : flip (ports g e) p.1 ⊆ insert p.1 (ports g e) := by
        intro i a;rw [flip_mem] at a;rw [mem_insert];tauto
      exact (card_le_card sub).trans ((card_insert_le ..).trans (Nat.succ_le_succ base))
    · exact Nat.le_succ_of_le base

theorem along {m : ℕ} {s : Stack V} (h : Thin m s) (l : List (Instr V)) :
    Thin (m+l.length) (l.foldl drive s) := by
  induction l generalizing s m with
  | nil => exact h
  | cons z zs ih =>
    rw [List.foldl_cons,List.length_cons,show m+(zs.length+1)=m+1+zs.length by omega]
    apply ih
    cases z with
    | inl a => exact ⟨grow h.1 a,fun e => Nat.le_succ_of_le (h.2 e)⟩
    | inr a => exact ⟨fun e => Nat.le_succ_of_le (h.1 e),grow h.2 a⟩

theorem state_thin {K : ℕ} (hp : 0<K) (d : ℕ) (E : ℕ → Edge V) (t : ℕ) :
    Thin 92 (state K d E t) := by
  let i := t/91
  let j := t%91
  have eq : clock i+j=t := by unfold clock i j;omega
  have a := partial_packet hp d E i j (by unfold j;omega)
  rw [eq] at a
  have ok := (history_ok hp d E i).1
  have b : Thin 1 (state K d E (clock i)) := by
    rw [(boundary hp d E i).2]
    exact ⟨packed ok.1 K,packed ok.2.1 K⟩
  have lim : 1+((packet K d E i).take j).length ≤ 92 := by rw [List.length_take];unfold j;omega
  have w := along b ((packet K d E i).take j)
  rw [state,a,List.foldl_append]
  exact ⟨fun e => (w.1 e).trans lim,fun e => (w.2 e).trans lim⟩

def lookup (S : Finset V) (g : Scene V) (e : Edge V) :=
  (ports g e).biUnion fun j => lamp S (g.cells e.1 j)

theorem lookup_eq (S : Finset V) (g : Scene V) (e : Edge V) :
    lookup S g e = colors S g e := by
  ext x
  simp only [lookup,ports,colors,mem_biUnion,mem_filter]
  constructor
  · rintro ⟨j,⟨a,b⟩,m⟩;exact ⟨j,a,by simpa [b]⟩
  · rintro ⟨j,a,b⟩
    split at b
    next h => exact ⟨j,⟨a,h⟩,b⟩
    next => simp at b

theorem palette_bound {m : ℕ} {g : Scene V} (h : Narrow m g) (S : Finset V) (e : Edge V) :
    (colors S g e).card ≤ m := by
  rw [← lookup_eq]
  exact (unionBound _ _ 1 (fun _ _ => by rw [lamp,first_size];exact min_le_left ..)).trans
    (by rw [Nat.mul_one];exact h e)

theorem keys_bound {m : ℕ} {g : Scene V} (h : Narrow m g) (S : Finset V) (e : Edge V) :
    (keys S g e).card ≤ m*m := by
  unfold keys
  split
  · rw [card_product];exact Nat.mul_le_mul (palette_bound h ..) (palette_bound h ..)
  · simp

end DynamicSpanners.Regroup.Link.Cycle
