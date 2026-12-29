import Detail.Layers
import Extension.Tokens
open SimpleGraph Finset Amplification Amplification.Product Extension.Tokens
namespace Detail.Example
noncomputable section
open scoped Classical

def arc (p : Fin 8 × Fin 2) := s(p.1,dest p.1 p.2)
def G : SimpleGraph (Fin 8) := fromRel (fun x y => ∃ i, dest x i = y)

lemma arcs : Function.Injective arc := by
  rintro ⟨x,i⟩ ⟨y,j⟩ h
  rcases Sym2.eq_iff.mp h with ⟨rfl,e⟩|⟨a,b⟩
  · exact Prod.ext rfl (regular.1 _ _ _ e)
  · change x = dest y j at a
    change dest x i = y at b
    exact (regular.2.1 x i j (by rw [b]; exact a.symm)).elim

lemma adjacent (x : Fin 8) (i : Fin 2) : G.Adj x (dest x i) := by
  have ne : x ≠ dest x i := fun e =>
    regular.2.2.1 x i (congrArg (fun a : Fin 8 => a.val % 2) e.symm)
  exact (fromRel_adj ..).mpr ⟨ne,.inl ⟨i,rfl⟩⟩

lemma sixteen : G.edgeFinset.card = 16 := by
  have eq : G.edgeFinset = univ.image arc := by
    ext e
    constructor
    · induction e using Sym2.inductionOn with
      | _ x y =>
        intro h
        have a : G.Adj x y := mem_edgeFinset.mp h
        rcases ((fromRel_adj ..).mp a).2 with ⟨i,rfl⟩|⟨i,rfl⟩
        · exact mem_image.mpr ⟨(x,i),mem_univ _,rfl⟩
        · exact mem_image.mpr ⟨(y,i),mem_univ _,Sym2.eq_swap⟩
    · intro h
      obtain ⟨⟨x,i⟩,_,rfl⟩ := mem_image.mp h
      exact mem_edgeFinset.mpr (adjacent x i)
  rw [eq,card_image_of_injective _ arcs]
  simp

def T : Finset (Fin 8) := univ
def vec2 (p : Fin 8 × Fin 8) : Fin 2 → T :=
  fun i => if i = 0 then ⟨p.1,mem_univ _⟩ else ⟨p.2,mem_univ _⟩
lemma inj2 : Function.Injective vec2 := by
  intro x y h
  exact Prod.ext (congrArg Subtype.val (congrFun h 0)) (congrArg Subtype.val (congrFun h 1))

def req (p : Request) := (first (by decide : 0 < 2) (vec2 (endpoints p).1),
  last (by decide : 0 < 2) (vec2 (endpoints p).2))

lemma req_inj : Function.Injective req := by
  intro p q h
  exact Extension.Tokens.unique (Prod.ext (inj2 (ports_inj _ (congrArg Prod.fst h)))
    (inj2 (ports_inj _ (congrArg Prod.snd h))))

def Q := univ.image req

theorem actual_obstruction (i : Fin 2) :
    Q.card = 256 ∧ ((graph G T 2).edgeFinset.filter (Extension.LayerEdge i)).card = 128 ∧
    ¬Nonempty (Q ↪ ↥((graph G T 2).edgeFinset.filter (Extension.LayerEdge i))) := by
  have hq : Q.card = 256 := by
    rw [Q,card_image_of_injective _ req_inj]; simp [Request]
  have he : ((graph G T 2).edgeFinset.filter (Extension.LayerEdge i)).card = 128 := by
    rw [edges_exact,sixteen]; simp [T]
  refine ⟨hq,he,?_⟩
  rintro ⟨f⟩
  have le := Fintype.card_le_of_injective f f.injective
  rw [Fintype.card_coe,Fintype.card_coe,hq,he] at le
  omega
end
end Detail.Example
