import EpicFail.RemainingStatements
noncomputable section
namespace EpicFail.Wenger

abbrev Node (K : Type) := K × K × K
abbrev Vertex (K : Type) (p : ℕ) := (Bool × Node K) ⊕ Fin p
variable {K : Type} [Field K] {p : ℕ}
def left (u : Node K) : Vertex K p := .inl (false,u)
def right (v : Node K) : Vertex K p := .inl (true,v)
def edge (z : K × K × K × K) : Sym2 (Vertex K p) :=
  let (a,b,c,d) := z
  s(left (a,b,c),right (d,a*d-b,a^2*d-c))

theorem inj : Function.Injective (edge (K := K) (p := p)) := by
  rintro ⟨a,b,c,d⟩ ⟨a',b',c',d'⟩ h
  simp [edge,left,right] at h
  grind

def Rel (u v : Node K) := u.1*v.1 = u.2.1 + v.2.1 ∧ u.1^2*v.1 = u.2.2 + v.2.2
variable {a b c d e f : Node K}

theorem left_ne (x : Rel a b) (y : Rel c b) (ne : a ≠ c) : a.1 ≠ c.1 := by
  intro h
  exact ne (Prod.ext h (Prod.ext
    (add_right_cancel (x.1.symm.trans (by rw [h,y.1])))
    (add_right_cancel (x.2.symm.trans (by rw [h,y.2])))))

theorem right_ne (x : Rel a b) (y : Rel a d) (ne : b ≠ d) : b.1 ≠ d.1 := by
  intro h
  exact ne (Prod.ext h (Prod.ext
    (add_left_cancel (x.1.symm.trans (by rw [h,y.1])))
    (add_left_cancel (x.2.symm.trans (by rw [h,y.2])))))

theorem no_square (ab : Rel a b) (cb : Rel c b) (cd : Rel c d) (ad : Rel a d)
    (ac : a ≠ c) (bd : b ≠ d) : False := by
  have h : (a.1-c.1)*(b.1-d.1) = 0 := by
    rw [sub_mul,mul_sub,mul_sub,ab.1,ad.1,cb.1,cd.1]; ring
  exact mul_ne_zero (sub_ne_zero.mpr (left_ne ab cb ac)) (sub_ne_zero.mpr (right_ne ab ad bd)) h

/-- Eliminate the last two coordinates from a putative six-cycle. -/
theorem no_hexagon (ab : Rel a b) (cb : Rel c b) (cd : Rel c d)
    (ed : Rel e d) (ef : Rel e f) (af : Rel a f) (ac : a ≠ c) (ae : a ≠ e) (bf : b ≠ f) :
    False := by
  have one : a.1*(b.1-f.1)+c.1*(d.1-b.1)+e.1*(f.1-d.1) = 0 := by
    rw [mul_sub,mul_sub,mul_sub,ab.1,af.1,cd.1,cb.1,ef.1,ed.1]; ring
  have two : a.1^2*(b.1-f.1)+c.1^2*(d.1-b.1)+e.1^2*(f.1-d.1) = 0 := by
    rw [mul_sub,mul_sub,mul_sub,ab.2,af.2,cd.2,cb.2,ef.2,ed.2]; ring
  have eq : (a.1-c.1)*(a.1-e.1)*(b.1-f.1) = 0 := by
    calc
      _ = (a.1^2*(b.1-f.1)+c.1^2*(d.1-b.1)+e.1^2*(f.1-d.1)) -
          (c.1+e.1)*(a.1*(b.1-f.1)+c.1*(d.1-b.1)+e.1*(f.1-d.1)) := by ring
      _ = 0 := by rw [one,two]; ring
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (left_ne ab cb ac))
    (sub_ne_zero.mpr (left_ne af ef ae))) (sub_ne_zero.mpr (right_ne ab af bf)) eq

variable [Fintype K] [DecidableEq K]
def graph (K : Type) [Field K] [Fintype K] [DecidableEq K] (p : ℕ) :
    Edges (Vertex K p) := Finset.univ.image edge

theorem size : (graph K p).card = Fintype.card K ^ 4 := by
  rw [graph, Finset.card_image_of_injective _ inj]
  simp; ring

omit [Field K] [DecidableEq K] in
theorem order : Fintype.card (Vertex K p) = 2*Fintype.card K ^ 3 + p := by
  simp [Vertex,Node]; ring

def color : Vertex K p → Bool
  | .inl a => a.1
  | .inr _ => false

variable {u v : Vertex K p}
theorem ends (he : s(u,v) ∈ graph K p) :
    (∃ a b, u = left a ∧ v = right b ∧ Rel a b) ∨
    (∃ a b, v = left a ∧ u = right b ∧ Rel a b) := by
  obtain ⟨⟨x,y,z,w⟩,_,eq⟩ := Finset.mem_image.mp he
  have rel : Rel (x,y,z) (w,x*w-y,x^2*w-z) := by unfold Rel; dsimp; constructor <;> ring
  rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl ⟨_,_,rfl,rfl,rel⟩
  · exact .inr ⟨_,_,rfl,rfl,rel⟩

theorem diff (he : s(u,v) ∈ graph K p) : color u ≠ color v := by
  rcases ends he with ⟨_,_,rfl,rfl,_⟩|⟨_,_,rfl,rfl,_⟩ <;> simp [color,left,right]

theorem simple (v : Vertex K p) : s(v,v) ∉ graph K p := fun h => diff h rfl

theorem stepL (h : s(left a,v) ∈ graph K p) : ∃ b, v = right b ∧ Rel a b := by
  rcases ends h with ⟨x,y,eq,hv,hxy⟩|⟨x,y,_,eq,_⟩
  · have : a = x := (Prod.mk.inj (Sum.inl.inj eq)).2
    exact ⟨_,hv,this.symm ▸ hxy⟩
  · simp [left,right] at eq

theorem stepR (h : s(right b,v) ∈ graph K p) : ∃ a, v = left a ∧ Rel a b := by
  rcases ends h with ⟨x,y,eq,_,_⟩|⟨x,y,hv,eq,hxy⟩
  · simp [left,right] at eq
  · have : b = y := (Prod.mk.inj (Sum.inl.inj eq)).2
    exact ⟨_,hv,this.symm ▸ hxy⟩

theorem rel (h : s(left a,right b) ∈ graph K p) : Rel a b := by
  obtain ⟨y,eq,hxy⟩ := stepL h
  have : b = y := (Prod.mk.inj (Sum.inl.inj eq)).2
  exact this.symm ▸ hxy

end EpicFail.Wenger
