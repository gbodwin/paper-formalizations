import Copies
namespace BH.Sample
open Finset

variable {V : Type} {E : V → V → Prop} {u v : V}

theorem simple_free {r} (p : Directed E u v r) :
    ∃ l, Route (Free E) u v 0 l ∧ l.Nodup ∧ l.length ≤ r := by
  classical
  have existslen : ∃ l, Route (Free E) u v 0 l ∧ l.length = r := by
    induction p with
    | nil => exact ⟨[],.nil _,rfl⟩
    | cons e _ ih =>
      obtain ⟨l,q,hl⟩ := ih
      exact ⟨_,by simpa using Route.cons (G:=Free E) (w:=0) ⟨e,rfl⟩ q,by simp [hl]⟩
  obtain ⟨l,a,hl⟩ := existslen
  have possible : ∃ m, ∃ l, Route (Free E) u v 0 l ∧ l.length = m := ⟨r,l,a,hl⟩
  obtain ⟨s,b,hs⟩ := Nat.find_spec possible
  have hg : Nonneg (Free E) := fun _ _ _ he => he.2.ge
  refine ⟨s,b,simple hg b ?_,hs.le.trans (Nat.find_min' possible ⟨_,a,hl⟩)⟩
  intro c q hq hc
  have eq := hc.antisymm (nonneg hg hq)
  rw [hs]
  subst c
  exact Nat.find_min' possible ⟨_,hq,rfl⟩

def Near (E : V → V → Prop) (L : ℕ) (u v : V) := ∃ m ≤ L, Directed E u v m

def Anchors (E : V → V → Prop) (L : ℕ) (T : Finset V) : Prop :=
  ∀ {u v m}, Directed E u v m → Near E L u v ∨
    ∃ x ∈ T, Near E L u x ∧ ∃ j < m, Directed E x v j

theorem get_anchors [Fintype V] (E : V → V → Prop) (L m : ℕ)
    (count : Fintype.card V * Fintype.card V * (Fintype.card V-L)^m < (Fintype.card V)^m) :
    ∃ T : Finset V, T.card ≤ m ∧ Anchors E L T := by
  classical
  have pick (e : V × V) : ∃ l : List V, ∀ r, Directed E e.1 e.2 r →
      Route (Free E) e.1 e.2 0 l ∧ l.Nodup ∧ l.length ≤ r := by
    by_cases h : ∃ r, Directed E e.1 e.2 r
    · obtain ⟨l,a,b,c⟩ := simple_free (Nat.find_spec h)
      exact ⟨l,fun r hr => ⟨a,b,c.trans (Nat.find_min' h hr)⟩⟩
    · exact ⟨[],fun r hr => False.elim (h ⟨r,hr⟩)⟩
  let F := fun e : V × V => (((pick e).choose.tail).take L).toFinset
  let S := univ.filter fun e => L ≤ (F e).card
  have hc : S.card * (Fintype.card V-L)^m < (Fintype.card V)^m := by
    apply lt_of_le_of_lt _ count
    apply Nat.mul_le_mul_right
    simpa only [Fintype.card_prod] using card_le_univ S
  obtain ⟨T,ht,hit⟩ := sample S F L m (fun _ hi => (mem_filter.mp hi).2) hc
  refine ⟨T,ht,?_⟩
  intro s t r p
  obtain ⟨a,b,c⟩ := (pick (s,t)).choose_spec r p
  generalize eq : (pick (s,t)).choose = l at a b c
  by_cases short : l.length ≤ L
  · exact .inl ⟨_,short,forget (fun e => e.1) a⟩
  right
  have large : L ≤ (F (s,t)).card := by
    unfold F
    rw [eq,List.toFinset_card_of_nodup (b.tail.sublist (List.take_sublist _ _)),List.length_take,List.length_tail]
    omega
  obtain ⟨x,hx,hx'⟩ := hit (s,t) (mem_filter.mpr ⟨mem_univ _,large⟩)
  unfold F at hx'
  rw [eq,List.mem_toFinset] at hx'
  obtain ⟨z,b',hz⟩ := List.mem_iff_append.mp hx'
  have hlen := congrArg List.length hz
  simp only [List.length_take,List.length_append,List.length_cons] at hlen
  cases l with
  | nil => simp at short
  | cons s' l =>
    simp only [List.tail_cons] at hz
    have ha : l = z ++ x :: (b' ++ l.drop L) := by
      calc
        l = l.take L ++ l.drop L := (List.take_append_drop _ _).symm
        _ = _ := by rw [hz]; simp
    have hlen' := congrArg List.length ha
    simp only [List.length_cons,List.length_append] at c hlen'
    rw [ha] at a
    obtain ⟨_,_,p₁,p₂,_⟩ := cut (l:=s'::z) (v:=x) (l':=b'++l.drop L) a
    exact ⟨x,hx,⟨_,by simp only [List.length_cons]; omega,forget (fun e => e.1) p₁⟩,
      _,by simp only [List.length_cons,List.length_append]; omega,forget (fun e => e.1) p₂⟩

end BH.Sample
#print axioms BH.Sample.get_anchors
