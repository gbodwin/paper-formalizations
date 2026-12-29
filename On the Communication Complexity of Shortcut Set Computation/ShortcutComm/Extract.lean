import ShortcutComm.Labels

/-! Lemma 22. Communicate a best successor or null on each side.
The last pair of nulls is charged to the last vertex. -/

namespace ShortcutComm.Labels
open Protocol

noncomputable section

variable {V : Type} [Fintype V] {A B G : Graph V} {x y : V} {l : Lab V}

def Good (G : Graph V) (l : Lab V) (x : V) : Option V → Prop
  | none => ∀ y, ¬ G x y
  | some u => G x u ∧ ∀ y, G x y → l y ≤ l u

theorem good_exists (G : Graph V) (l : Lab V) (x : V) : ∃ u, Good G l x u := by
  rcases best_attained G l x with ⟨hz,_⟩ | ⟨u,hu,he⟩
  · exact ⟨none,hz⟩
  · exact ⟨some u,hu,fun _ h => le_trans (best_edge h) (le_of_eq he)⟩

def propose (l : Lab V) (x : V) (G : Graph V) : Option V :=
  (good_exists G l x).choose

def prefer (l : Lab V) : Option V → Option V → Option V
  | none, b => b
  | some a, none => some a
  | some a, some b => if l a < l b then some b else some a

omit [Fintype V] in
theorem Good.merge {a b : Option V} (ha : Good A l x a) (hb : Good B l x b) :
    Good (A ⊔ B) l x (prefer l a b) := by
  cases a with
  | none =>
    cases b with
    | none =>
      intro y h
      exact Or.elim h (ha y) (hb y)
    | some b =>
      refine ⟨Or.inr hb.1, ?_⟩
      intro y h
      exact Or.elim h (fun e => False.elim (ha y e)) (hb.2 y)
  | some a =>
    cases b with
    | none =>
      refine ⟨Or.inl ha.1,?_⟩
      intro y h
      exact Or.elim h (ha.2 y) (fun e => False.elim (hb y e))
    | some b =>
      rw [prefer]
      split
      · rename_i hlt
        refine ⟨Or.inr hb.1,?_⟩
        intro y h
        exact Or.elim h (fun e => le_trans (ha.2 y e) (le_of_lt hlt)) (hb.2 y)
      · rename_i hn
        refine ⟨Or.inl ha.1,?_⟩
        intro y h
        exact Or.elim h (ha.2 y) (fun e => le_trans (hb.2 y e) (Nat.le_of_not_gt hn))

def vote (l : Lab V) (x : V) : Protocol (Graph V) (Graph V) (Option V) :=
  (exchange (propose l x) (propose l x)).map fun p => prefer l p.1 p.2

def voteBits (V : Type) [Fintype V] := 2 * Nat.clog 2 (Fintype.card V + 1)

theorem vote_spec (A B : Graph V) (l : Lab V) (x : V) :
    Good (A ⊔ B) l x ((vote l x).out A B) ∧ (vote l x).cost A B = voteBits V := by
  simp only [vote, out_map, out_exchange, cost_map, cost_exchange]
  refine ⟨Good.merge (good_exists A l x).choose_spec (good_exists B l x).choose_spec, ?_⟩
  rw [voteBits,width,Fintype.card_option]

/-- Tail of the path starting at x. -/
def follow (l : Lab V) : ℕ → V → Protocol (Graph V) (Graph V) (List V)
  | 0, _ => done []
  | fuel+1, x => (vote l x).bind fun
    | none => done []
    | some y => (follow l fuel y).map (List.cons y)

variable [DecidableEq V] {M : Finset V} {D : ℕ}

structure Found (G : Graph V) (M : Finset V) (l : Lab V) (x : V) (xs : List V) : Prop where
  route : Route G x xs
  count : l x ≤ (fresh M (x :: xs)).length

theorem follow_spec (hg : DAG (A ⊔ B)) (h : Fixed (A ⊔ B) M D l)
    (x : V) (fuel : ℕ) (hf : (future (A ⊔ B) x).card ≤ fuel) :
    Found (A ⊔ B) M l x ((follow l fuel x).out A B) ∧
    (follow l fuel x).cost A B = (((follow l fuel x).out A B).length + 1) * voteBits V := by
  induction fuel generalizing x with
  | zero =>
    have hp : 0 < (future (A ⊔ B) x).card :=
      Finset.card_pos.mpr ⟨x,mem_future.mpr (.refl _)⟩
    omega
  | succ fuel ih =>
    obtain ⟨ho,hc⟩ := vote_spec A B l x
    rw [follow,out_bind,cost_bind,hc]
    cases he : (vote l x).out A B with
    | none =>
      rw [he] at ho
      have hz : best (A ⊔ B) l x ≤ 0 :=
        Finset.sup_le fun u hu => False.elim (ho u (mem_succs.mp hu))
      simp only [out_done,cost_done,List.length_nil,Nat.zero_add,Nat.one_mul,Nat.add_zero]
      exact ⟨⟨.stop _,by rw [fresh_cons,h.eq x]; omega⟩,True.intro⟩
    | some y =>
      rw [he] at ho
      have he' : (A ⊔ B : Graph V) x y := ho.1
      have hm : best (A ⊔ B) l x ≤ l y :=
        Finset.sup_le fun u hu => ho.2 u (mem_succs.mp hu)
      have hlt := future_lt hg he'
      obtain ⟨hy,cy⟩ := ih y (by omega)
      simp only [out_map,cost_map,List.length_cons,cy]
      refine ⟨⟨.step he' hy.route, ?_⟩, ?_⟩
      · have := hy.count
        rw [fresh_cons,h.eq x]
        omega
      · simp only [Nat.add_mul, Nat.one_mul]; omega

/-- Both parties learn the whole path. Local computation to choose
the root from the common label table is free. -/
def extract (l : Lab V) (x : V) : Protocol (Graph V) (Graph V) (List V) :=
  (follow l (Fintype.card V) x).map (List.cons x)

theorem extract_spec (hg : DAG (A ⊔ B)) (h : Fixed (A ⊔ B) M D l) (x : V) :
    ∃ xs, (extract l x).out A B = x :: xs ∧ Found (A ⊔ B) M l x xs ∧
      (extract l x).cost A B = ((extract l x).out A B).length * voteBits V := by
  obtain ⟨hp,hc⟩ := follow_spec hg h x _ (Finset.card_le_univ _)
  simp only [extract,out_map,cost_map,List.length_cons]
  exact ⟨_,rfl,hp,hc⟩

end
end ShortcutComm.Labels
