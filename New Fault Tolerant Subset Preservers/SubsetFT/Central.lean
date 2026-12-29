import SubsetFT.TerminalFaults
namespace SubsetFT.Central
open Scale Review Select
variable {n L : Nat} {s t x y v : Fin n} {G : Rel n} {l k m : Hit.V n}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {w : Cost n A}

/-- Both distances here are hop counts *along the selected original route*. -/
def Middle (s : Fin n) (k : Hit.V n) (L : Nat) (v : Fin n) :=
  ∃ b q : Hit.V n, s::k = b ++ v::q ∧ L ≤ b.length ∧ L ≤ q.length

theorem nonzero (pos : Positive G w) (un : Unique G w)
    (orig : Pick G w s t k) (long : 0 < k.length)
    (now : Pick (cut G (.vertex x)) w s t l) : l ≠ [] := by
  rintro rfl
  have eq : s = t := now.choose_spec.1.1
  subst t
  have nil : Pick G w s s [] := ⟨0,⟨rfl,rfl⟩,.nil,fun _ r => r.ge pos⟩
  rw [only un (fun _ _ e => e) orig nil] at long
  contradiction

/-- ICALP Lemma 21, lines 579–611. A common vertex would preserve one
whole side, and the other side would still cost at least one hop. -/
theorem avoids (pos : Positive G w) (un : Unique G w)
    (orig : Pick G w s t k) (now : Pick (cut G (.vertex x)) w s t l)
    (hl : 0 < L) (short : l.length ≤ L) (mid : Middle s k L v) :
    v ∉ s::l := by
  intro mem
  obtain ⟨b,q,eq,bl,ql⟩ := mid
  obtain ⟨c,r,el⟩ := List.append_of_mem mem
  obtain ⟨a,ea,_,pa,pq,_⟩ := Suffix.divide orig eq
  obtain ⟨d,_,ed,pd,pr,_⟩ := Suffix.divide now el
  have len := congrArg List.length ea
  simp only [List.length_cons,List.length_append,List.length_nil] at len
  have dn := List.length_pos_iff.mpr (nonzero pos un pa (by omega) pd)
  have rn := List.length_pos_iff.mpr (nonzero pos un pq (by omega) pr)
  rw [ed,List.length_append] at short
  by_cases h : x ∈ v::q
  · have nd : (b ++ v::q).Nodup := eq ▸ nodup pos orig
    have dis := (List.pairwise_append.mp nd).2.2
    have xb : x ∉ b := fun hx => dis x hx x h rfl
    have xv := Suffix.liveEnd pd (List.length_pos_iff.mp dn)
    have miss : x ∉ s::a := by simp [ea,xb,xv]
    have same := congrArg List.length (Suffix.unaffected un pa pd miss)
    omega
  have same := congrArg List.length (Suffix.unaffected un pq pr h)
  omega

/-- Even for different failed vertices, compare winners in the *same*
twice-cut graph. There is no assumption of reachability after arbitrary faults. -/
theorem collision (pos : Positive G w) (un : Unique G w)
    (orig : Pick G w s t k) (hl : 0 < L) (hx : Middle s k L x) (hy : Middle s k L y)
    (p : Pick (cut G (.vertex x)) w s t l) (sl : l.length ≤ L)
    (q : Pick (cut G (.vertex y)) w s t m) (sm : m.length ≤ L) : l = m := by
  have a := survive (cutSub _ _) p (intact p.choose_spec.1 (avoids pos un orig p hl sl hy))
  have b := survive (cutSub _ _) q (intact q.choose_spec.1 (avoids pos un orig q hl sm hx))
  have flip : cut (cut G (.vertex y)) (.vertex x) = cut (cut G (.vertex x)) (.vertex y) := by
    funext i j
    exact propext ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩
  rw [flip] at b
  exact only un (fun _ _ e => e.1.1) a b

end SubsetFT.Central
