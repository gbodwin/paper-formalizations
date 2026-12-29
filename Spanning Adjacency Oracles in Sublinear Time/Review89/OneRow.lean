import Review89.Matching

/-! The single-high-edge promise alone need not cause a full scan.
For a complete graph with one heavy perfect matching and all other edges
unit, a single row determines a linear-size weighted three-spanner. -/
namespace Spanning.Review89.Weighted
open Finset
variable {n M : ℕ} {Hvy : Net n} {a x b : Vertex n}

/-- In any undirected graph the row at a can always be recovered from
the other endpoint rows. This rules out literal necessity of reading
all rows even without assumptions on the weights. -/
theorem omit_row (a : Vertex n) (c d : Cost n)
    (agree : ∀ v, v ≠ a → ∀ u, c (key v u) = d (key v u)) :
    ∀ e ∈ full n, c e = d e := by
  intro e m
  have h := canonical (simple n) m
  by_cases z : e.1 = a
  · have y : e.2 ≠ a := by rw [← z]; exact (simple n e m).ne.symm
    rw [← h,key_swap]
    exact agree e.2 y _
  rw [← h]
  exact agree e.1 z _

def unit (Hvy : Net n) (M : ℕ) : Cost n :=
  fun e => if e ∈ Hvy then M*M else 1

def spokes (a x b : Vertex n) : Net n :=
  insert (key x b) (((univ.erase a).erase x).image (key a))

theorem heavy_promise (mh : Matching Hvy) (big : 2 ≤ M) :
    OneHeavy (unit Hvy M) M := by
  have test (u v) : M < unit Hvy M (key u v) ↔ key u v ∈ Hvy := by
    unfold unit
    split
    · exact iff_of_true (by nlinarith) (by assumption)
    · exact iff_of_false (by omega) (by assumption)
  refine ⟨fun _ _ => by unfold unit; split <;> nlinarith,?_⟩
  intro v
  obtain ⟨w,m,u⟩ := mh.2 v
  exact ⟨w,⟨mh.1 m,(test ..).mpr m⟩,fun y h => u y ((test ..).mp h.2)⟩

theorem tree (mh : Matching Hvy) (big : 2 ≤ M) (mate : key a x ∈ Hvy)
    (ba : b ≠ a) (bx : b ≠ x) :
    (spokes a x b).card ≤ n-1 ∧
      Stretches (full n) (spokes a x b) (unit Hvy M) 3 := by
  have ax := (link ..).mp (mh.1 mate)
  have uniq (v w y : Vertex n) (x1 : key v w ∈ Hvy) (x2 : key v y ∈ Hvy) : w = y := by
    obtain ⟨_,_,u⟩ := mh.2 v
    exact (u w x1).trans (u y x2).symm
  have mem (v : Vertex n) (va : v ≠ a) (vx : v ≠ x) :
      key a v ∈ spokes a x b :=
    mem_insert_of_mem (mem_image.mpr ⟨v,mem_erase.mpr ⟨vx,
      mem_erase.mpr ⟨va,mem_univ _⟩⟩,rfl⟩)
  have sub : spokes a x b ⊆ full n := by
    intro e g
    rcases mem_insert.mp g with rfl|h
    · exact (link ..).mpr bx.symm
    obtain ⟨v,f,rfl⟩ := mem_image.mp h
    exact (link ..).mpr (mem_erase.mp (mem_erase.mp f).2).1.symm
  have light (v : Vertex n) (va : v ≠ a) (vx : v ≠ x) :
      Route (spokes a x b) (unit Hvy M) a v 1 := by
    have notH : key a v ∉ Hvy := fun z => vx (uniq a v x z mate)
    simpa [unit,notH] using Route.edge (c:=unit Hvy M) (mem v va vx)
  have notH : key x b ∉ Hvy := fun z =>
    ba (uniq x b a z (by rwa [key_swap]))
  have branch : Route (spokes a x b) (unit Hvy M) x b 1 := by
    have m : key x b ∈ spokes a x b := mem_insert_self ..
    simpa [unit,notH] using Route.edge (c:=unit Hvy M) m
  have toAll (v : Vertex n) :
      Within (spokes a x b) (unit Hvy M) a v (if v = x then 2 else 1) := by
    by_cases e : v = x
    · subst v
      exact ⟨1+1,by simp,.join (light b ba bx) branch.rev⟩
    by_cases q : v = a
    · subst v; exact ⟨0,Nat.zero_le _,.nil a⟩
    exact ⟨1,by simp [e],light v q e⟩
  constructor
  · unfold spokes
    apply (card_insert_le ..).trans
    have h := card_image_le (s:=((univ.erase a).erase x)) (f:=key a)
    rw [card_erase_of_mem (mem_erase.mpr ⟨ax.symm,mem_univ _⟩),card_erase_of_mem
      (mem_univ _),card_univ,Fintype.card_fin] at h
    have two : 2 ≤ n := by
      have ne : a.val ≠ x.val := fun eq => ax (Fin.ext eq)
      omega
    omega
  · apply extend sub
    intro v w m
    obtain ⟨i,l,r⟩ := toAll v
    obtain ⟨j,q,s⟩ := toAll w
    have pos := (heavy_promise mh big).1 _ m
    have ne := (link ..).mp m
    refine ⟨i+j,?_,.join r.rev s⟩
    split at l <;> split at q <;> first | omega | grind

/-- A deterministic function of the weight row at vertex a.
The vertices b₁,b₂ are fixed distinct alternatives to a. -/
noncomputable def decode (a b₁ b₂ : Vertex n) (M : ℕ) (row : Vertex n → ℕ) : Net n :=
  if h : ∃ y, M < row y then
    let x := h.choose
    spokes a x (if x = b₁ then b₂ else b₁)
  else ∅

theorem one_row (mh : Matching Hvy) (big : 2 ≤ M) (a b₁ b₂ : Vertex n)
    (one : b₁ ≠ a) (two : b₂ ≠ a) (diff : b₁ ≠ b₂) :
    let row := fun y => if y = a then 0 else unit Hvy M (key a y)
    let H := decode a b₁ b₂ M row
    H.card ≤ n-1 ∧ Stretches (full n) H (unit Hvy M) 3 := by
  intro row H
  have eq (y) : M < row y ↔ key a y ∈ Hvy := by
    by_cases g : y = a
    · subst y
      have m : key a a ∉ Hvy := fun z => (link ..).mp (mh.1 z) rfl
      simp [row,m]
    simp only [row,ite_eq_right g,unit]
    split
    · exact iff_of_true (by nlinarith) (by assumption)
    · exact iff_of_false (by omega) (by assumption)
  obtain ⟨x,m,_⟩ := mh.2 a
  have e : ∃ y, M < row y := ⟨x,(eq x).mpr m⟩
  have w := (eq _).mp e.choose_spec
  unfold H decode
  rw [dite_eq_left e]
  dsimp only
  split
  · rename_i h
    exact tree mh big w two (by rwa [h,ne_comm])
  · rename_i h
    exact tree mh big w one (Ne.symm h)

end Spanning.Review89.Weighted
