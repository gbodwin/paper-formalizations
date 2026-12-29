import SubsetFT.Central
namespace SubsetFT.Central
open Scale Review Select
variable {n L : Nat} {s t x y v : Fin n} {G : Rel n} {l k m : Hit.V n}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {w : Cost n A}

def ends (s : Fin n) (k : Hit.V n) (L : Nat) :=
  (s::k).take L ++ (s::k).drop ((s::k).length - L)

theorem cover (mem : x ∈ s::k) : x ∈ ends s k L ∨ Middle s k L x := by
  obtain ⟨b,q,e⟩ := List.append_of_mem mem
  by_cases h : b.length < L
  · left
    unfold ends
    rw [e]
    apply List.mem_append_left
    rw [List.take_append]
    apply List.mem_append_right
    have eq : L-b.length = L-b.length-1+1 := by omega
    rw [eq,List.take_succ_cons]
    exact List.mem_cons_self
  by_cases g : q.length < L
  · left
    unfold ends
    rw [e]
    apply List.mem_append_right
    have le : (b ++ x::q).length - L ≤ b.length := by
      rw [List.length_append,List.length_cons]
      omega
    rw [List.drop_append_of_le_length le]
    exact List.mem_append_right _ List.mem_cons_self
  exact .inr ⟨b,q,e,by omega,by omega⟩

/-- Lines 613–618. Count lists only, with repetition allowed in the cover.
The two end windows may overlap, including when the original has ≤ 2L hops. -/
theorem shortCount (pos : Positive G w) (un : Unique G w)
    (orig : Pick G w s t k) (hl : 0 < L) :
    ∃ D : Hit.Family n, D.length ≤ 1 + 2*L ∧
      ∀ x ∈ s::k, ∀ l, Pick (cut G (.vertex x)) w s t l → l.length ≤ L → l ∈ D := by
  classical
  have each : ∀ i, ∃ l, ∀ m, Pick (cut G (.vertex i)) w s t m → l = m := by
    intro i
    by_cases e : ∃ m, Pick (cut G (.vertex i)) w s t m
    · obtain ⟨m,h⟩ := e
      exact ⟨m,fun _ u => only un (cutSub _ _) h u⟩
    exact ⟨[],fun m h => False.elim (e ⟨m,h⟩)⟩
  let F := fun i m => Middle s k L i ∧ Pick (cut G (.vertex i)) w s t m ∧ m.length ≤ L
  have middle : ∃ l, ∀ i m, F i m → l = m := by
    by_cases ex : ∃ i m, F i m
    · obtain ⟨i,m,h,p,len⟩ := ex
      exact ⟨m, fun _ _ b => collision pos un orig hl h b.1 p len b.2.1 b.2.2⟩
    exact ⟨[],fun i m h => False.elim (ex ⟨i,m,h⟩)⟩
  obtain ⟨a,ha⟩ := middle
  refine ⟨a :: (ends s k L).map (fun i => Classical.choose (each i)),?_,?_⟩
  · simp only [ends,List.length_cons,List.length_map,List.length_append,List.length_take,
      List.length_drop]
    omega
  intro i h m p len
  rcases cover (L:=L) h with e|mid
  · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,e,Classical.choose_spec (each i) m p⟩)
  exact List.mem_cons.mpr (.inl (ha i m ⟨mid,p,len⟩).symm)

end SubsetFT.Central
