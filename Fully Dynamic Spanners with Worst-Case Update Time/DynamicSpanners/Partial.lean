import DynamicSpanners.Cluster
namespace DynamicSpanners
open Finset
variable {V : Type*} [LinearOrder V] [Fintype V]

inductive Mode | three | five
def Mode.k : Mode → ℕ | .three => 3 | .five => 5
def Mode.cost (m : Mode) (n z : ℕ) := n + z * (match m with | .three => n | .five => z)
def Mode.emit (m : Mode) (G : Graph V) (S : Finset V) :=
  match m with | .three => A3 G S | .five => A5 G S

structure Partial (k d a : ℕ) (G H R : Graph V) : Prop where
  left : Sub H G
  right : Sub R G
  cover : ∀ ⦃x y⦄, Adj G x y → Adj R x y ∨ Within H k x y
  size : H.card ≤ a
  degree : Degree R d

theorem partialAt (m : Mode) (G : Graph V) (S : Finset V) (d : ℕ) (h : Hits G S d) :
    Partial m.k d (m.cost (Fintype.card V) S.card) G (m.emit G S) (B d G) := by
  have edge : ∀ x y, (x,y) ∈ G → ¬Adj (B d G) x y → Within (m.emit G S) m.k x y := by
    intro x y e a
    cases m
    · exact lemma34 h e a
    · exact lemma35 h e a
  refine ⟨?_, B_sub .., ?_, ?_, B_degree d G⟩
  · cases m
    · exact A_sub (f := incoming G S) fun _ => filter_subset ..
    · exact A_sub (f := between G S) fun _ => filter_subset ..
  · intro x y e
    by_cases b : Adj (B d G) x y
    · exact .inl b
    right
    rcases e with e | e
    · exact edge x y e b
    · exact (edge y x e (fun z => b z.rev)).rev
  · cases m
    · unfold Mode.emit A3 Mode.cost
      simpa only [card_product, card_univ] using
        (A_size (G := G) (S := S) (K := S ×ˢ univ) (f := incoming G S))
    · unfold Mode.emit A5 Mode.cost
      simpa only [card_product] using
        (A_size (G := G) (S := S) (K := S ×ˢ S) (f := between G S))

def bottom (m : Mode) (d : ℕ) (S : Finset V) (G : Graph V) := m.emit G S ∪ B d G

theorem bottom_spec (m : Mode) (d : ℕ) (S : Finset V) (G : Graph V) (h : Hits G S d) :
    Sub (bottom m d S G) G ∧ Covers m.k G (bottom m d S G) ∧
    (bottom m d S G).card ≤ m.cost (Fintype.card V) S.card + Fintype.card V * d := by
  have a := partialAt m G S d h
  refine ⟨sub_union a.left a.right, splice a.cover ?_,
    (card_union_le ..).trans (Nat.add_le_add a.size (B_size ..))⟩
  intro x y e
  exact ⟨1,by cases m <;> decide,.step e (.nil _)⟩

theorem corollaries33_37 (m : Mode) (d : ℕ) (S : Finset V) (G : Graph V) (h : Hits G S d) :
    Spanner m.k G (bottom m d S G) ∧
    (bottom m d S G).card ≤ m.cost (Fintype.card V) S.card + Fintype.card V * d := by
  obtain ⟨a,b,c⟩ := bottom_spec m d S G h
  exact ⟨adjacency a b,c⟩

variable {G H R G' H' R' : Graph V} {k d a d' a' : ℕ}

theorem Partial.union (p : Partial k d a G H R) (q : Partial k d' a' G' H' R') :
    Partial k (d+d') (a+a') (G ∪ G') (H ∪ H') (R ∪ R') := by
  have l : Sub G (G ∪ G') := .of_subset subset_union_left
  have r : Sub G' (G ∪ G') := .of_subset subset_union_right
  refine ⟨sub_union (p.left.trans l) (q.left.trans r), sub_union (p.right.trans l)
    (q.right.trans r), ?_, (card_union_le ..).trans (Nat.add_le_add p.size q.size), ?_⟩
  · intro x y e
    have z : Adj G x y ∨ Adj G' x y := by
      simp only [Adj, mem_union] at e ⊢
      exact or_or_or_comm.mp e
    rcases z with z | z
    · exact (p.cover z).imp (fun h => Sub.of_subset subset_union_left h)
        fun h => h.mono (.of_subset subset_union_left)
    · exact (q.cover z).imp (fun h => Sub.of_subset subset_union_right h)
        fun h => h.mono (.of_subset subset_union_right)
  · intro x
    have eq : out (R ∪ R') x = out R x ∪ out R' x := by ext; simp [out]
    rw [eq]
    exact (card_union_le ..).trans (Nat.add_le_add (p.degree x) (q.degree x))

end DynamicSpanners
