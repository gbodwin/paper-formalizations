import AllFour.Capped
open Finset
namespace WA.Exec.Four
open Pair (Trail)
variable {V : Type} [LinearOrder V] [Fintype V] {N : Network V} {F A : Ed V}
    {x y z : V} {Z : Finset V} {a : ℝ} {i k L : ℕ} {r : Trail V}
local notation "n" => Fintype.card V

/-- Each constrained optimum is simple by positivity. A table of n layers
therefore suffices even when no ordinary geodesic fits the cap. -/
theorem dynamic (p : Path N.real F x y a i A Z) (le : i ≤ L)
    (short : ∀ b, Feasible N.real F x y i b → a ≤ b) (sz : #Z ≤ k) :
    #(A \ F) = i ∧ ∃ r, (x,r) ∈ layers N F y L k ∧ (r.cost:ℝ) ≤ a ∧ r.count ≤ i := by
  induction p generalizing k with
  | nil z =>
    cases k with
    | zero => simp at sz
    | succ k =>
      obtain ⟨u,m,lt,h⟩ := improve (N := N) (F := F) (x := z) (y := z)
        (r := Pair.start z) (k := k) (Pair.options_iff.mpr (.inl ⟨rfl,rfl⟩)) le
      exact ⟨by simp,u,m,by simpa [Pair.start] using lt,h⟩
  | @step x z y a i A Z e q ih =>
    have ne : x ∉ Z := by
      intro hx
      obtain ⟨b,c,j,m,_,_,_,_,l,w,eq,em,_⟩ := q.cut hx
      linarith [l.nn,short c ⟨m,by omega,_,_,w⟩,N.real.pos _ e]
    have shorter : ∀ b, Feasible N.real F z y i b → a ≤ b := by
      rintro b ⟨j,hj,_,_,p⟩
      linarith [short _ ⟨_,Nat.add_le_add_left hj _,_,_,.step e p⟩]
    have size : #(insert x Z) ≤ k := by convert sz using 2; ext; simp
    rw [card_insert_of_notMem ne] at size
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨price,t,ht,lt,ct⟩ := ih (by omega) shorter (show #Z ≤ k by omega)
      have count : (Pair.step N F x z t).count ≤ miss F s(x,z) + i := by
        by_cases hf : s(x,z) ∈ F <;> simp [Pair.step,miss,hf,ct]
      obtain ⟨u,mem,lu,cu⟩ := improve (N := N) (F := F) (x := x) (y := y)
        (r := Pair.step N F x z t) (k := k) (Pair.options_iff.mpr (.inr ⟨z,t,ht,e,rfl⟩)) (count.trans le)
      refine ⟨?_,u,mem,lu.trans ?_,cu.trans count⟩
      · suffices h : #((insert s(x,z) A) \ F) = miss F s(x,z)+i by
          convert h using 3; ext; simp
        have out : s(x,z) ∉ A := fun h => ne (q.both h).1
        by_cases hf : s(x,z) ∈ F
        · simp [insert_sdiff_of_mem,hf,miss,price]
        rw [insert_sdiff_of_notMem _ hf,card_insert_of_notMem (fun h => out (mem_sdiff.mp h).1),price]
        simp [miss,hf,Nat.add_comm]
      · simp only [Pair.step,Rat.cast_add]
        exact add_le_add le_rfl lt

theorem complete (p : Feasible N.real F x y L a) :
    ∃ r, limited N F L x y = some r ∧ (r.cost:ℝ) ≤ a := by
  obtain ⟨b,⟨i,hi,A,Z,path⟩,short⟩ := minimum ⟨_,p⟩
  obtain ⟨_,t,mem,lt,_⟩ := dynamic path hi (fun c h => short c (h.relax hi)) (card_le_univ _)
  have m : t ∈ (layers N F y L n).filterMap (fun p => if p.1 = x then some p.2 else none) :=
    List.mem_filterMap.mpr ⟨(x,t),mem,by simp⟩
  obtain ⟨r,e,le,_⟩ := Pair.best_le m
  exact ⟨r,e,le.trans (lt.trans (short _ p))⟩

theorem optimal (e : limited N F L x y = some r) :
    Path N.real F x y (r.cost:ℝ) r.count r.edges r.nodes ∧
    #(r.edges \ F) = r.count ∧ r.count ≤ L ∧
    ∀ b, Feasible N.real F x y L b → (r.cost:ℝ) ≤ b := by
  obtain ⟨le,p⟩ := limited_sound e
  have best (b) (h : Feasible N.real F x y L b) : (r.cost:ℝ) ≤ b := by
    obtain ⟨t,et,lt⟩ := complete h
    rw [e] at et
    cases et
    exact lt
  exact ⟨p,(dynamic p le (fun b h => best b (h.relax le)) (card_le_univ _)).1,le,best⟩

end WA.Exec.Four
