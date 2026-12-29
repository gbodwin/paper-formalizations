import ClockDFS
namespace ShortcutRAM.Components
variable {G : Net} {V : List ℕ} {f : Labels} {p q : Book} {x y z i j : ℕ} {xs ys : List ℕ}

theorem distinct_rank {e : Labels} (h : xs.Pairwise (fun a b => e b < e a))
    (a : x ∈ xs) (b : y ∈ xs) (eq : e x = e y) : x=y := by
  induction xs with
  | nil => contradiction
  | cons z zs ih =>
    obtain ⟨less,ord⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp a with rfl|aa <;> rcases List.mem_cons.mp b with rfl|bb
    · rfl
    · exact False.elim ((less _ bb).ne eq.symm)
    · exact False.elim ((less _ aa).ne eq)
    exact ih ord aa bb

theorem first_pass (s : Story V G f p) (nil : p.live=[]) (all : V ⊆ p.past)
    (src : ∀ x y, G x y → x∈V) :
    ∃ r : Forest G, p.past.Pairwise (fun x y => r.leaveAt y < r.leaveAt x) := by
  obtain ⟨d,e,k,t⟩ := s.clock
  let enter := fun x => if x ∈ p.past then d x else k+2*x
  let leave := fun x => if x ∈ p.past then e x else k+2*x+1
  have a (x) (h : x∈p.past) : enter x=d x := ite_eq_left h
  have b (x) (h : x∈p.past) : leave x=e x := ite_eq_left h
  have seen : p.seen=p.past := by rw [Book.seen,nil,List.nil_append]
  refine ⟨⟨enter,leave,?_,?_,?_,?_⟩,?_⟩
  · intro x y eq
    unfold leave at eq
    split at eq <;> split at eq
    · exact distinct_rank t.rank (by assumption) (by assumption) eq
    · have := (t.leave x (by assumption)).2;omega
    · have := (t.leave y (by assumption)).2;omega
    omega
  · intro x
    by_cases hx : x ∈ p.past
    · rw [a _ hx,b _ hx];exact (t.leave x hx).1
    simp [enter,leave,hx]
  · intro x y g
    have hx := all (src _ _ g)
    obtain ⟨hy,h⟩ := t.scan x hx y g
    rw [seen] at hy
    rw [a _ hy,b _ hx];exact h
  · intro x y lo hi
    by_cases hx : x∈p.past
    · rw [a _ hx] at lo
      rw [b _ hx] at hi ⊢
      have hy : y∈p.past := by
        by_contra hn
        have := (t.leave x hx).2
        rw [show enter y=k+2*y from ite_eq_right hn] at hi;omega
      rw [a _ hy] at lo hi
      rw [b _ hy]
      obtain ⟨reach,fin⟩ := t.nesting x (seen.symm ▸ hx) y (seen.symm ▸ hy) lo (fun _ => hi)
      exact ⟨reach,(fin hx).imp_right And.right⟩
    rw [show enter x=k+2*x from ite_eq_right hx] at lo
    rw [show leave x=k+2*x+1 from ite_eq_right hx] at hi
    by_cases hy : y∈p.past
    · have lt := (t.leave y hy)
      rw [a _ hy] at lo;omega
    rw [show enter y=k+2*y from ite_eq_right hy] at lo hi
    have eq : x=y := by omega
    subst y;exact ⟨(same_self _ _).1,Or.inl rfl⟩
  · apply t.rank.imp_of_mem
    intro x y hx hy h
    change leave y < leave x
    rwa [b _ hx,b _ hy]

end ShortcutRAM.Components
