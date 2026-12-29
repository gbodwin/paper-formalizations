import Profiles
namespace BH.Source
open BH.Sample Finset
open Classical
variable {V W : Type} {G : Network V} {S : Finset V}

def Stable (G : Network V) (S : Finset V) :=
  ∀ ⦃x y w⦄, G x y w → x ∈ S → y ∈ S

structure Copy (S : Finset V) (W : Type) where
  put : V → W
  back : W → V
  left : ∀ x ∈ S, back (put x) = x

def Copy.network (f : Copy S W) (G : Network V) : Network W := fun x y w =>
  f.put (f.back x) = x ∧ f.put (f.back y) = y ∧ f.back x ∈ S ∧ f.back y ∈ S ∧
  G (f.back x) (f.back y) w

theorem realize_n (ne : S.Nonempty) (n : ℕ) (bound : S.card ≤ n) :
    ∃ (W : Type) (_ : Fintype W), Fintype.card W = n ∧ Nonempty (Copy S W) := by
  obtain ⟨x,hx⟩ := ne
  let W := ↥S ⊕ Fin (n-S.card)
  let f : V → W := fun u => Sum.inl (if h : u ∈ S then ⟨u,h⟩ else ⟨x,hx⟩)
  let g : W → V := Sum.elim Subtype.val (fun _ => x)
  refine ⟨W,inferInstance,by simp [W,Nat.add_sub_of_le bound],⟨⟨f,g,?_⟩⟩⟩
  intro u hu
  simp [f,g,hu]

variable (f : Copy S W)
theorem Copy.send {x y w} (a : x ∈ S) (b : y ∈ S) (e : G x y w) :
    f.network G (f.put x) (f.put y) w := by
  unfold Copy.network
  rw [f.left x a,f.left y b]
  exact ⟨rfl,rfl,a,b,e⟩

theorem Copy.lift {x y w m} (stable : Stable G S) (r : Trip G x y w m) (a : x ∈ S) :
    Trip (f.network G) (f.put x) (f.put y) w m := by
  induction r with
  | nil => exact .nil _
  | cons e _ ih => exact .cons (f.send a (stable e a) e) (ih (stable e a))

theorem Copy.lower {x y w m} (r : Trip (f.network G) x y w m) (a : f.put (f.back x) = x) :
    Trip G (f.back x) (f.back y) w m ∧ f.put (f.back y) = y := by
  induction r with
  | nil => exact ⟨.nil _,a⟩
  | cons e _ ih =>
    obtain ⟨p,h⟩ := ih e.2.1
    exact ⟨.cons e.2.2.2.2 p,h⟩

theorem Copy.rigid {P : ℕ → V} {m : ℕ} (stable : Stable G S)
    (hp : ∀ i ≤ m, P i ∈ S) (h : Rigid G m P) : Rigid (f.network G) m (fun i => f.put (P i)) := by
  obtain ⟨steps,c,⟨⟨k,hk⟩,low⟩,rigid⟩ := h
  have l := f.left _ (hp 0 (Nat.zero_le _))
  have r := f.left _ (hp m le_rfl)
  have st : f.put (f.back (f.put (P 0))) = f.put (P 0) := congrArg f.put l
  refine ⟨?_,c,⟨⟨k,f.lift stable hk (hp _ (Nat.zero_le _))⟩,?_⟩,?_⟩
  · intro i hi
    obtain ⟨_,e⟩ := steps i hi
    exact ⟨_,f.send (hp _ hi.le) (hp _ hi) e⟩
  · intro d t q
    have q' := (f.lower q st).1
    rw [l,r] at q'
    exact low d t q'
  intro u i j a b p q eq
  obtain ⟨p',hu⟩ := f.lower p st
  have q' := (f.lower q hu).1
  rw [l] at p'
  rw [r] at q'
  obtain ⟨len,e⟩ := rigid _ _ _ _ _ p' q' eq
  exact ⟨len,hu.symm.trans (congrArg f.put e)⟩

theorem Copy.inc {t : V → ℕ} (up : Increases G t) :
    Increases (f.network G) (fun x => t (f.back x)) :=
  fun _ _ _ e => up e.2.2.2.2

theorem Copy.nn (nn : Nonneg G) : Nonneg (f.network G) :=
  fun _ _ _ e => nn e.2.2.2.2

theorem Copy.zero (zero : ZeroNet G) : ZeroNet (f.network G) :=
  fun _ _ _ e => zero e.2.2.2.2

theorem Copy.single (single : Single G) : Single (f.network G) :=
  fun _ _ _ _ a b => single a.2.2.2.2 b.2.2.2.2
end BH.Source
