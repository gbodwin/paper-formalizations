import SubsetFT.LastMark
namespace SubsetFT.Suffix
open Std Scale Select Review Uniform Rect
variable {n L : Nat} {s x t : Fin n} {G H : Rel n} {l k : Hit.V n}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {w : Cost n A}

omit [Scale A] in
theorem optimalHops (pr : projects G (unit n) w) (sub : Sub H G)
    (p : Pick H w s t l) : Best H (unit n) s t l.length := by
  obtain ⟨_,r,b⟩ := p
  obtain ⟨_,q,h⟩ := pr sub r b
  rw [← Draw.cost q]
  exact h

theorem original (pos : Positive G w) (p : Pick (cut G (.vertex x)) w s t l) :
    ∃ k, Pick G w s t k :=
  existsPick pos (p.choose_spec.2.1.mono (cutSub _ _))

theorem unaffected (un : Unique G w) (orig : Pick G w s t k)
    (now : Pick (cut G (.vertex x)) w s t l) (miss : x ∉ s::k) : k = l :=
  only un (cutSub _ _) (survive (cutSub _ _) orig (intact orig.choose_spec.1 miss)) now

theorem nearWhenShort (pr : projects G (unit n) w)
    (orig : Pick G w s t k) (now : Pick (cut G (.vertex x)) w s t l)
    (mem : x ∈ s::k) (short : l.length ≤ L) :
    k.length ≤ L ∧ Within G (unit n) x t L := by
  have co := optimalHops pr (fun _ _ e => e) orig
  have cn := optimalHops pr (cutSub _ _) now
  have bound := Nat.le_trans (co.2 (cn.1.mono (cutSub _ _))) short
  obtain ⟨b,q,eq⟩ := List.append_of_mem mem
  obtain ⟨a,_,e,_,part,_⟩ := divide orig eq
  rw [e,List.length_append] at bound
  exact ⟨by rw [e,List.length_append];exact bound,_,
    (optimalHops pr (fun _ _ e => e) part).1,by omega⟩

/-- If the failed vertex cannot reach t in L hops, this short selected
replacement is exactly the selected intact route to t. -/
theorem farIntact (pos : Positive G w) (pr : projects G (unit n) w) (un : Unique G w)
    (now : Pick (cut G (.vertex x)) w s t l) (far : ¬Within G (unit n) x t L)
    (short : l.length ≤ L) : Pick G w s t l := by
  obtain ⟨k,orig⟩ := original pos now
  have miss : x ∉ s::k := fun h => far (nearWhenShort pr orig now h short).2
  rwa [← unaffected un orig now miss]

/-- The last L possible fault locations before the terminal. -/
def sites (s : Fin n) (k : Hit.V n) (L : Nat) :=
  (s::k).dropLast.drop (k.length-L)

theorem siteBound (s : Fin n) (k : Hit.V n) (L : Nat) : (sites s k L).length ≤ L := by
  simp only [sites,List.length_drop,List.length_dropLast,List.length_cons];omega

theorem siteMem (pr : projects G (unit n) w) (orig : Pick G w s t k)
    (mem : x ∈ s::k) (ne : x ≠ t) (near : Within G (unit n) x t L) :
    x ∈ sites s k L := by
  obtain ⟨b,q,eq⟩ := List.append_of_mem mem
  obtain ⟨a,u,e,_,part,_⟩ := divide orig eq
  have best := optimalHops pr (fun _ _ e => e) part
  obtain ⟨_,p,l⟩ := near
  have lim := Nat.le_trans (best.2 p) l
  have le : k.length-L ≤ b.length := by
    have h := congrArg List.length u
    rw [List.length_cons,List.length_append,List.length_cons,List.length_nil] at h
    rw [e,List.length_append];omega
  cases q with
  | nil => exact False.elim (ne part.choose_spec.1.1)
  | cons v q =>
    rw [sites,eq,List.dropLast_append_cons,List.dropLast_cons_of_ne_nil (by simp),
      List.drop_append_of_le_length le]
    exact List.mem_append_right _ List.mem_cons_self

omit [Scale A] in
theorem liveEnd (now : Pick (cut G (.vertex x)) w s t l) (ne : l ≠ []) : x ≠ t := by
  obtain ⟨a,q,best⟩ := now
  clear best
  induction l generalizing s a with
  | nil => contradiction
  | cons v l ih =>
    obtain ⟨e,_,p,_⟩ := q
    by_cases h : l = []
    · subst l
      have z : v = t := p.1
      exact fun g => e.2.2 (z.trans g.symm)
    exact ih h _ p
end SubsetFT.Suffix
