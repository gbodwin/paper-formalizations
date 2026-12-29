import TokenProof.Arrange
import TokenProof.Charge
import Detail.Double
open Finset SimpleGraph Amplification Amplification.Product
open scoped Classical
namespace TokenProof
noncomputable section
variable {V Q B S : Type} {G : SimpleGraph V} {s t : V} {e : Sym2 V}
  {a h k : ℕ}

lemma reverse (o : Requires G s t e) : Requires G t s e := by
  refine ⟨o.1.symm,fun w hw => ?_⟩
  have m := o.2 w.reverse (by rw [Walk.length_reverse,hw,dist_comm])
  simpa using m

lemma neq (o : Requires G s t e) : s ≠ t := by
  rintro rfl
  have m := o.2 .nil (by simp)
  simp at m

lemma leaves_color (hg : TwoColor G) (p : S → V) : TwoColor (Leaves.graph G p) := by
  obtain ⟨c,hc⟩ := hg
  refine ⟨Sum.elim c (fun y => Detail.other (c (p y))),?_⟩
  rintro (x|x) (y|y) h
  · exact hc h
  · change x = p y at h
    subst x; exact Detail.distinct _
  · change y = p x at h
    subst y; exact (Detail.distinct _).symm
  · exact False.elim h

variable [Fintype S]
def ports (V S : Type) [Fintype S] : Finset (V ⊕ S) := univ.image Sum.inr

def leaf (V : Type) (x : S) : ports V S :=
  ⟨Sum.inr x,mem_image_of_mem _ (mem_univ _)⟩

lemma leaf_inj (V S : Type) [Fintype S] :
    Function.Injective (leaf V (S := S)) := by
  intro x y h
  exact Sum.inr.inj (congrArg Subtype.val h)

lemma size (V S : Type) [Fintype S] : (ports V S).card = Fintype.card S := by
  rw [ports,card_image_of_injective _ Sum.inr_injective,card_univ]

def turn (x : Q × Bool) := (x.1,!x.2)
lemma twice (x : Q × Bool) : turn (turn x) = x := by simp [turn]

variable [Fintype Q]
lemma ports_reg (V : Type) {f : Q × Bool → S} (good : regular a h f) :
    regular a h (leaf V ∘ f) ∧ regular a h (leaf V ∘ f ∘ turn) := by
  have l : regular a h (leaf V ∘ f) := by
    rintro ⟨p,hp⟩
    obtain ⟨x,_,rfl⟩ := mem_image.mp hp
    have eq : fib (leaf V ∘ f) (leaf V x) = fib f x := by
      ext y
      rw [mem,mem,Function.comp_apply,(leaf_inj V S).eq_iff]
    exact eq.symm ▸ good x
  refine ⟨l,fun y => ?_⟩
  have eq : (fib (leaf V ∘ f ∘ turn) y).card = (fib (leaf V ∘ f) y).card := by
    apply card_bij (fun x _ => turn x)
    · intro x hx; rw [mem] at hx ⊢; exact hx
    · intro x _ z _ he; exact (Function.Involutive.injective twice) he
    · intro x hx
      rw [mem] at hx
      exact ⟨turn x,mem.mpr (by simpa [Function.comp,twice] using hx),twice x⟩
  rw [eq]; exact l y

def assign (p : S → V) (f : Q × Bool → S) (edge : Q × B ↪ Sym2 V)
    (owned : ∀ q b, Requires G (p (f (q,false))) (p (f (q,true))) (edge (q,b))) :
    Ownership (Leaves.graph G p) (leaf V ∘ f) (leaf V ∘ f ∘ turn) B where
  edge x b := Sym2.map Sum.inl (edge (x.1,b))
  tag x := x.2
  distinct := by
    rintro ⟨q,u⟩ b ⟨t,v⟩ c eq tag
    have ht := edge.injective (Sym2.map.injective Sum.inl_injective eq)
    obtain ⟨h1,h2⟩ := Prod.mk.inj ht
    exact ⟨Prod.ext h1 tag,h2⟩
  owned := by
    rintro ⟨q,u⟩ b
    have o := owned q b
    have ne : f (q,false) ≠ f (q,true) := fun eq => neq o (congrArg p eq)
    have req := (Leaves.required ne o).1
    cases u
    · exact req
    · exact reverse req
end
end TokenProof
