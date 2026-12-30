import Final
set_option autoImplicit false
namespace Bridge.Clean
variable {X Y Z : Type}

def square (s : List X) := s.flatMap (fun x => s.map (fun y => (x,y)))

theorem sqLength (s : List X) : (square s).length = s.length*s.length := by
  simp [square,List.length_flatMap,List.map_const',List.sum_replicate_nat]

@[simp] theorem inSquare {s : List X} {x y : X} :
    (x,y) ∈ square s ↔ x ∈ s ∧ y ∈ s := by
  simp [square]

theorem sqND {s : List X} (nd : s.Nodup) : (square s).Nodup := by
  suffices h : ∀ t : List X, t.Nodup → (t.flatMap fun x => s.map (fun y => (x,y))).Nodup from h s nd
  intro t h
  induction t with
  | nil => simp
  | cons x t ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp h
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨mapDistinct nd (fun _ _ _ _ e => (Prod.mk.inj e).2),ih ht,?_⟩
    rintro ⟨a,b⟩ mem c hc eq
    subst c
    simp at mem hc
    exact hx (mem.2 ▸ hc.1)

noncomputable def collisions (s : List X) (f : X → Y) :=
  select (square s) (fun z => f z.1 = f z.2 ∧ z.1 ≠ z.2)

theorem near (s : List X) (f : X → Y) (x : X) (hx : x ∈ s) (nd : s.Nodup) :
    mass s f (f x) ≤ mass (collisions s f) Prod.fst x + 1 := by
  let g := fun y : X => (x,y)
  let u := select s (fun y => f y = f x)
  let v := select (collisions s f) (fun z => z.1 = x)
  have le : u.length ≤ ((x,x)::v).length := by
    apply cardMap (f := g) (sub.nodup nd)
    · intro y hy
      by_cases eq : x = y
      · exact List.mem_cons.mpr (.inl (Prod.ext rfl eq.symm))
      · obtain ⟨hs,hf⟩ := sel.mp hy
        exact List.mem_cons.mpr (.inr (sel.mpr
          ⟨sel.mpr ⟨inSquare.mpr ⟨hx,hs⟩,hf.symm,eq⟩,rfl⟩))
    · exact fun _ _ _ _ eq => (Prod.mk.inj eq).2
  exact le

/-- A general incidence budget from the number of ordered pairs in a fiber. -/
theorem collisionBudget {s : List X} {l : List Y} {f : X → Y}
    (nd : s.Nodup) (fit : ∀ x ∈ s, f x ∈ l) (B : Nat)
    (cap : (collisions s f).length ≤ B) :
    s.length ≤ l.length + B ∧
    (s.length ≤ 4*l.length ∨ s.length*s.length ≤ 8*l.length*B) := by
  let t := collisions s f
  have claim : ∀ r : Nat, s.length ≤ l.length*r + (select s (fun x => r < mass s f (f x))).length ∧
      (select s (fun x => r < mass s f (f x))).length*r ≤ B := by
    intro r
    let P := fun x => r < mass s f (f x)
    let u := select s (fun x => ¬ P x)
    have small : u.length ≤ l.length*r := by
      apply capacity u f l r (fun x hx => fit x (sel.mp hx).1)
      intro q _
      by_cases h : mass s f q ≤ r
      · exact Nat.le_trans (mono sub) h
      have nil : select u (fun x => f x = q) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro x hx
        obtain ⟨hu,eq⟩ := sel.mp hx
        have hno : ¬ r < mass s f (f x) := (sel.mp hu).2
        rw [eq] at hno; omega
      unfold mass count; rw [nil]; exact Nat.zero_le _
    have part' : (select s P).length + u.length = s.length := part s P
    constructor
    · change s.length ≤ l.length*r + (select s P).length; omega
    · apply Nat.le_trans _ cap
      apply minimum t Prod.fst _ r (sub.nodup nd)
      intro x hx
      obtain ⟨hs,hn⟩ := sel.mp hx
      have bound := near s f x hs nd
      unfold t; omega
  constructor
  · obtain ⟨a,b⟩ := claim 1
    rw [Nat.mul_one] at a b; omega
  by_cases lo : s.length ≤ 4*l.length
  · exact .inl lo
  right
  have pos : 0 < l.length := by
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil s (List.length_pos_iff.mp (by omega))
    exact List.length_pos_of_mem (fit x hx)
  let r := s.length/(2*l.length)
  let h := (select s (fun x => r < mass s f (f x))).length
  obtain ⟨a,b⟩ := claim r
  change s.length ≤ l.length*r + h at a
  change h*r ≤ B at b
  have low : 2*l.length*r ≤ s.length := Nat.mul_div_le _ _
  have hi : s.length < 2*l.length*(r+1) := Nat.lt_mul_div_succ _ (by omega)
  rw [Nat.mul_succ] at hi
  rw [Nat.mul_assoc] at hi low
  have largeH : s.length ≤ 2*h := by omega
  have largeR : s.length ≤ 4*(l.length*r) := by omega
  have mul := Nat.mul_le_mul largeR largeH
  have id : 4*(l.length*r)*(2*h) = 8*l.length*(h*r) := by
    rw [show 8 = 4*2 by rfl]; ac_rfl
  rw [id] at mul
  exact Nat.le_trans mul (Nat.mul_le_mul_left _ b)
end Bridge.Clean
