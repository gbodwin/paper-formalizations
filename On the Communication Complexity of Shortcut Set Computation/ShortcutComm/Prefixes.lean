import ShortcutComm.Queries

/-! Finite prefixes of QueryPath. There is no charge for additional
calls after exhaustion. One response is returned for every call, with
the empty list denoting failure to find a qualifying path. -/

namespace ShortcutComm.Queries
open Labels Cover Protocol
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {A B : Graph V}
  {M : Finset V} {D L : ℕ} {t : Tables V}

def session (D : ℕ) : ℕ → Finset V → Tables V →
    Protocol (Graph V) (Graph V) (List (List V))
  | 0, _, _ => done []
  | j+1, M, t =>
    (ask D t).bind fun p =>
      (update M (mark M p) D t).bind fun u =>
        (session D j (mark M p) u).map (List.cons p)

/-- Lemma 23. The split into extraction and maintenance is exact. -/
theorem session_spec (hg : DAG (A ⊔ B)) (hs : Short (A ⊔ B) L)
    (ht : Stable A B M D t) (j : ℕ) :
    ((session D j M t).out A B).length = j ∧
    ∃ k b e : ℕ, (session D j M t).cost A B = e + b ∧
      Updates A B D M t b ∧ k * D + 2 * M.card ≤ 2 * Fintype.card V ∧
      e ≤ k * (L * voteBits V) := by
  induction j generalizing M t with
  | zero =>
    refine ⟨rfl,0,0,0,rfl,.stop M t,?_,by simp⟩
    simpa using Nat.mul_le_mul_left 2 M.card_le_univ
  | succ j ih =>
    let p := (ask D t).out A B
    let N := mark M p
    let u := (update M N D t).out A B
    have hmn : M ⊆ N := Finset.subset_union_left
    have hu : Stable A B N D u := (update_spec ht hmn).1
    obtain ⟨hl,k,b,e,hc,hb,hk,he⟩ := ih hu
    obtain ⟨ha,hw⟩ := ask_spec hg ht
    have hcost : (session D (j+1) M t).cost A B =
        ((ask D t).cost A B + e) + ((update M N D t).cost A B + b) := by
      simp only [session,cost_bind,cost_map]
      change (ask D t).cost A B + ((update M N D t).cost A B + (session D j N u).cost A B) = _
      rw [hc]
      omega
    constructor
    · simp only [session,out_bind,out_map,List.length_cons]
      exact congrArg Nat.succ hl
    · have hstep := Updates.next hmn hb
      rcases hw with ⟨hp,_⟩ | ⟨x,xs,hp,hroute,hl',hcard⟩
      · refine ⟨k,_,_,hcost,hstep,?_,?_⟩
        · exact le_trans (Nat.add_le_add_left
            (Nat.mul_le_mul_left 2 (Finset.card_le_card hmn)) _) hk
        · rw [ha,hp]; simpa using he
      · refine ⟨k+1,_,_,hcost,hstep,?_,?_⟩
        · change N.card = M.card + _ at hcard
          rw [Nat.succ_mul]
          omega
        · rw [ha,hp,Nat.succ_mul,Nat.add_comm (k * _)]
          exact Nat.add_le_add (Nat.mul_le_mul_right _ (hs x xs hroute)) he

/-- Lemma 15, including initialization, for any requested number of
queries with the Section 4 longest-path promise. -/
theorem all_queries (hD : 1 ≤ D) (hd : D ≤ Fintype.card V)
    (hg : DAG (A ⊔ B)) (hs : Short (A ⊔ B) L) (j : ℕ) :
    let start := Labels.init V D
    let run := start.bind (session D j ∅)
    (run.out A B).length = j ∧
    run.cost A B ≤ (12 * (Fintype.card V * D) + 2 + 2 * Fintype.card V +
      2 * Fintype.card V / D * L) * voteBits V := by
  obtain ⟨hi,ci⟩ := init_spec A B hD
  obtain ⟨hl,k,b,e,hc,hb,hk,he⟩ := session_spec hg hs hi j
  simp only [out_bind,cost_bind]
  refine ⟨hl,?_⟩
  rw [hc]
  have hw := wordBits_le (V := V) hd
  have hlen : k ≤ 2 * Fintype.card V / D :=
    (Nat.le_div_iff_mul_le hD).mpr (le_trans (Nat.le_add_right _ _) hk)
  have hb' := le_trans (hb.bits hi) (Nat.mul_le_mul_left _ hw)
  have ci' := le_trans ci (Nat.mul_le_mul_left _ hw)
  have he' := le_trans he (Nat.mul_le_mul_right _ hlen)
  rw [Nat.add_mul, Nat.mul_assoc (2 * Fintype.card V / D)]
  have hsum := Nat.add_le_add ci' hb'
  rw [← Nat.add_mul] at hsum
  have ht : (Labels.init V D).cost A B + b ≤
      (12 * (Fintype.card V * D) + 2 + 2 * Fintype.card V) * voteBits V :=
    le_trans hsum (Nat.mul_le_mul_right _ (by omega))
  omega

end
end ShortcutComm.Queries
