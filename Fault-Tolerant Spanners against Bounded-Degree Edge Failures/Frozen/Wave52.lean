prelude
import Greedy52
namespace Waves
open JointCover
variable {V E : Type} [DecidableEq V] {g : E → V × V}
    {G : List E} {x y : V} {t i j : Nat} {P : List E}

abbrev Table (V E : Type) := List (V × List E)
def lookup (T : Table V E) (x : V) := (T.find? (fun z => z.1 == x)).map Prod.snd
def Has (T : Table V E) (v : V) := ∃ p, (v,p) ∈ T

theorem read {T : Table V E} (eq : lookup T x = some P) : (x,P) ∈ T := by
  unfold lookup at eq
  obtain ⟨⟨a,q⟩,he,h⟩ := Option.map_eq_some_iff.mp eq
  have hm := List.mem_of_find?_eq_some he
  have hx : a = x := by have h₁ := List.find?_some he; simpa using h₁
  exact (Prod.ext hx h : (a,q)=(x,P)) ▸ hm

theorem found {T : Table V E} (h : Has T x) : ∃ p, lookup T x = some p := by
  unfold lookup
  cases he : T.find? (fun z => z.1 == x) with
  | none =>
    obtain ⟨p,hp⟩ := h
    have := List.find?_eq_none.mp he _ hp
    simp at this
  | some z => exact ⟨z.2,rfl⟩

def extend (T : Table V E) (a b : V) (e : E) : Table V E :=
  match lookup T a with
  | none => []
  | some p => [(b,p++[e])]
def wave (g : E → V × V) (G : List E) (x : V) : Nat → Table V E
  | 0 => [(x,[])]
  | i+1 =>
    let T := wave g G x i
    T ++ G.flatMap fun e =>
      extend T (g e).1 (g e).2 e ++ extend T (g e).2 (g e).1 e

theorem good (x : V) (g : E → V × V) (G : List E) (i : Nat) :
    ∀ z ∈ wave g G x i, Connects g G i (x,z.1) z.2 := by
  induction i with
  | zero =>
    intro z hz
    rw [wave] at hz
    subst_vars
    rw [List.mem_singleton.mp hz]
    exact ⟨.stay _,Nat.le_refl _,by simp⟩
  | succ i ih =>
    intro z hz
    rw [wave] at hz
    rcases List.mem_append.mp hz with h|h
    · exact ⟨(ih _ h).1,Nat.le_succ_of_le (ih _ h).2.1,(ih _ h).2.2⟩
    obtain ⟨e,he,hm⟩ := List.mem_flatMap.mp h
    have aux (a b) (s : Trail g a b [e]) (h : z ∈ extend (wave g G x i) a b e) :
        Connects g G (i+1) (x,z.1) z.2 := by
      unfold extend at h
      split at h
      · contradiction
      rename_i p hp
      rw [List.mem_singleton.mp h]
      obtain ⟨ht,hl,hs⟩ := ih _ (read hp)
      refine ⟨.join ht s,by simpa using hl,?_⟩
      intro w hw
      rcases List.mem_append.mp hw with ha|ha
      · exact hs _ ha
      · exact (List.mem_singleton.mp ha).symm ▸ he
    exact (List.mem_append.mp hm).elim (aux _ _ (.step _)) (aux _ _ (.flip (.step _)))

theorem keep (h : Has (wave g G x i) y) (le : i ≤ j) : Has (wave g G x j) y := by
  induction le with
  | refl => exact h
  | step _ ih =>
    obtain ⟨p,hp⟩ := ih
    rw [wave]
    exact ⟨p,List.mem_append_left _ hp⟩

theorem cross {e : E} (he : e ∈ G) (x : V) (i : Nat) :
    (Has (wave g G x i) (g e).1 → Has (wave g G x (i+1)) (g e).2) ∧
    (Has (wave g G x i) (g e).2 → Has (wave g G x (i+1)) (g e).1) := by
  rw [wave]
  constructor <;> intro ha <;> obtain ⟨p,hp⟩ := found ha <;>
    refine ⟨p++[e],List.mem_append_right _ (List.mem_flatMap.mpr ⟨e,he,?_⟩)⟩
  · exact List.mem_append_left _ (by simp [extend,hp])
  · exact List.mem_append_right _ (by simp [extend,hp])

theorem travel {a b : V} (w : Trail g a b P) (sub : ∀ e ∈ P, e ∈ G) (x : V) :
    ∀ i, (Has (wave g G x i) a → Has (wave g G x (i+P.length)) b) ∧
      (Has (wave g G x i) b → Has (wave g G x (i+P.length)) a) := by
  induction w with
  | stay _ => intro i;exact ⟨id,id⟩
  | step e => exact fun i => cross (sub e (by simp)) x i
  | flip _ ih => exact fun i => (ih sub i).symm
  | @join a b c p q _ _ left right =>
    have l := left (fun _ he => sub _ (List.mem_append_left _ he))
    have r := right (fun _ he => sub _ (List.mem_append_right _ he))
    intro i
    rw [List.length_append,← Nat.add_assoc]
    constructor
    · exact fun h => (r _).1 ((l _).1 h)
    · rw [Nat.add_right_comm]
      exact fun h => (l _).2 ((r _).2 h)

def path (g : E → V × V) (G : List E) (t : Nat) (q : V × V) :=
  lookup (wave g G q.1 t) q.2

theorem sound {q : V × V} (h : path g G t q = some P) : Connects g G t q P :=
  good _ _ _ _ _ (read h)

theorem complete {q : V × V} (h : path g G t q = none) : ¬AtMost g G t q := by
  obtain ⟨x,y⟩ := q
  rintro ⟨p,w,hl,hs⟩
  have u : Has (wave g G x 0) x := ⟨[],by simp [wave]⟩
  have v := (travel w hs x 0).1 u
  obtain ⟨_,hc⟩ := found (keep v (by simpa using hl : 0+p.length ≤ t))
  have := h.symm.trans hc;contradiction
end Waves
