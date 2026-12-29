import EpicFail.ListSolve
namespace EpicFail.Work
open Search

variable {V : Type*} {m n : ℕ}

/-- Boolean weight oracle. Ties can be resolved by list order. -/
abbrev Comparator (V : Type*) := Sym2 V → Sym2 V → Bool

def place (cmp : Comparator V) (a : Sym2 V) : List (Sym2 V) → Meter (List (Sym2 V))
  | [] => ([a],1)
  | b::L => if cmp a b then (a::b::L,1) else
      let r := place cmp a L
      (b::r.1,r.2+1)

def order (cmp : Comparator V) : List (Sym2 V) → Meter (List (Sym2 V))
  | [] => ([],1)
  | a::L =>
    let r := order cmp L
    let z := place cmp a r.1
    (z.1,r.2+z.2+1)

variable {cmp : Comparator V} {w : Weight V} {A : List (Sym2 V)}

theorem place_spec (a : Sym2 V) (L : List (Sym2 V)) :
    (place cmp a L).1.Perm (a::L) ∧ (place cmp a L).2 ≤ L.length+1 := by
  induction L with
  | nil => simp [place]
  | cons b L ih =>
    rw [place]
    split
    · exact ⟨List.Perm.refl _,by simp⟩
    · exact ⟨(ih.1.cons _).trans (List.Perm.swap _ _ _),Nat.succ_le_succ ih.2⟩

theorem order_spec (cmp : Comparator V) (L : List (Sym2 V)) :
    (order cmp L).1.Perm L ∧ (order cmp L).2 ≤ 1+L.length*(L.length+2) := by
  induction L with
  | nil => simp [order]
  | cons b L ih =>
    obtain ⟨p,t⟩ := place_spec (cmp := cmp) b (order cmp L).1
    rw [ih.1.length_eq] at t
    simp only [order,List.length_cons]
    refine ⟨p.trans (ih.1.cons b),?_⟩
    have step := Nat.mul_le_mul_left L.length (show L.length+2 ≤ L.length+1+2 by omega)
    rw [Nat.succ_mul]
    omega

theorem sorted (hc : ∀ a ∈ A, ∀ b ∈ A, cmp a b = true ↔ w b ≤ w a) :
    Sorted (order cmp A).1 w := by
  induction A with
  | nil => simp [order,Sorted]
  | cons a A ih =>
    have pre := ih (fun x hx y hy => hc x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
    have ok : ∀ b ∈ (order cmp A).1, cmp a b = true ↔ w b ≤ w a := fun b hb =>
      hc _ (List.mem_cons_self) _ (List.mem_cons_of_mem _ ((order_spec cmp A).1.mem_iff.mp hb))
    change Sorted (place cmp a (order cmp A).1).1 w
    generalize (order cmp A).1 = L at pre ok ⊢
    clear ih
    induction L with
    | nil => simp [place,Sorted]
    | cons b L aux =>
      obtain ⟨all,rest⟩ := List.pairwise_cons.mp pre
      have ha := ok b List.mem_cons_self
      rw [place]
      split
      · rename_i h
        apply List.pairwise_cons.mpr
        refine ⟨?_,List.pairwise_cons.mpr ⟨all,rest⟩⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl|hx
        · exact ha.mp h
        · exact (all x hx).trans (ha.mp h)
      · rename_i h
        apply List.pairwise_cons.mpr
        refine ⟨?_,aux rest (fun c hm => ok c (List.mem_cons_of_mem _ hm))⟩
        intro x hx
        rcases List.mem_cons.mp ((place_spec (cmp := cmp) a L).1.mem_iff.mp hx) with rfl|hx
        · exact le_of_not_ge (mt ha.mpr h)
        · exact all x hx

variable [LinearOrder V] {xs : List V}

def traverse (xs : List V) (k f : ℕ) : List (Sym2 V) → Meter (List (Sym2 V))
  | [] => ([],1)
  | e::L =>
    let r := traverse xs k f L
    let z := cut r.1 xs (ends e).1 (ends e).2 (2*k-1) k
    (if z.1.length ≤ (2*k-1)*f then e::r.1 else r.1, r.2+(z.2+z.1.length+5))

def edgeCost (n m : ℕ) := cutCost n m+m+5

theorem traverse_spec (full : ∀ x, x ∈ xs) (k f : ℕ) (hk : 0 < k)
    (simple : ∀ x, s(x,x) ∉ A) (nd : A.Nodup) (size : A.length ≤ m) :
    let r := traverse xs k f A
    r.1.toFinset = build xs k f A ∧ r.1.Nodup ∧ r.1.length ≤ A.length ∧
    r.2 ≤ 1+A.length*edgeCost xs.length m := by
  induction A with
  | nil => simp [traverse,build]
  | cons e L ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp nd
    have sm : ∀ x, s(x,x) ∉ L := fun x h => simple x (List.mem_cons_of_mem _ h)
    obtain ⟨eq,nod,sz,cap⟩ := ih sm nd (by simpa using (Nat.le_of_succ_le size))
    let r := traverse xs k f L
    let z := cut r.1 xs (ends e).1 (ends e).2 (2*k-1) k
    have ne : (ends e).1 ≠ (ends e).2 := by
      intro h
      apply simple (ends e).2
      rw [← h,show s((ends e).1,(ends e).1) = e by rw [h]; exact h ▸ endpoints_ok e]
      exact List.mem_cons_self
    have bound : r.1.length ≤ m := sz.trans (Nat.le_of_succ_le size)
    obtain ⟨out,ded,cost⟩ := cut_spec bound nod full ne (2*k-1) k
    have sub := (theorem_seven_two r.1.toFinset full ne (show k ≤ 2*k-1 by omega)).1
    have eqLen : z.1.length = (query xs r.1.toFinset e k).card := by
      rw [← List.toFinset_card_of_nodup ded,out]; rfl
    have sl : z.1.length ≤ m := eqLen.le.trans ((Finset.card_le_card sub).trans
      ((List.toFinset_card_le (l := r.1)).trans bound))
    have step : z.2+z.1.length+5 ≤ edgeCost xs.length m :=
      Nat.add_le_add_right (Nat.add_le_add cost sl) 5
    have missing : e ∉ r.1 := by
      intro he
      have hm : e ∈ build xs k f L := eq ▸ List.mem_toFinset.mpr he
      rw [build_eq] at hm
      exact no (List.mem_toFinset.mp (run_sub _ _ hm))
    have cmpLen : z.1.length = (query xs (build xs k f L) e k).card := eqLen.trans
      (congrArg (fun J => (query xs J e k).card) eq)
    simp only [traverse,build,List.length_cons,Nat.succ_mul L.length,← Nat.add_assoc 1]
    change (if z.1.length ≤ _ then e::r.1 else r.1).toFinset = _ ∧ _ ∧ _ ∧ _
    have work := Nat.add_le_add cap step
    by_cases h : z.1.length ≤ (2*k-1)*f
    · have h' := cmpLen ▸ h
      simp only [show (traverse xs k f L) = r from rfl, show cut r.1 xs _ _ (2*k-1) k = z from rfl,
        h,h',↓reduceIte,List.toFinset_cons,List.length_cons]
      exact ⟨congrArg (insert e) eq,List.nodup_cons.mpr ⟨missing,nod⟩,Nat.succ_le_succ sz,work⟩
    · have h' := cmpLen ▸ h
      simp only [show (traverse xs k f L) = r from rfl, show cut r.1 xs _ _ (2*k-1) k = z from rfl,
        h,h',↓reduceIte]
      exact ⟨eq,nod,sz.trans (Nat.le_succ _),work⟩

end EpicFail.Work
