prelude
import Algorithm

/-! Simple cycles and the elimination of repetitions in projected walks. -/
namespace Girth
open JointCover
variable {V : Type} {G : List (V × V)} {x y z : V} {a b : List V}

structure Simple (G : List (V × V)) : Prop where
  distinct : G.Nodup
  noLoops : ∀ e ∈ G, e.1 ≠ e.2
  noReverse : ∀ e ∈ G, e.swap ∉ G

def Adj (G : List (V × V)) (x y : V) := (x,y) ∈ G ∨ (y,x) ∈ G

/-- Stores the successive vertices following the initial vertex. -/
inductive Walk (G : List (V × V)) : V → V → List V → Prop
  | stop (x : V) : Walk G x x []
  | step {x y z l} : Adj G x y → Walk G y z l → Walk G x z (y::l)

theorem Walk.append (p : Walk G x y a) (q : Walk G y z b) : Walk G x z (a++b) := by
  induction p with
  | stop => exact q
  | step h _ ih => exact .step h (ih q)

theorem suffix (p : Walk G x y a) (nd : (x::a).Nodup) (hz : z ∈ x::a) :
    ∃ b, Walk G z y b ∧ (z::b).Nodup ∧ b.length ≤ a.length := by
  induction p with
  | stop =>
    obtain rfl := List.mem_singleton.mp hz
    exact ⟨[],.stop _,nd,Nat.le_refl _⟩
  | step h q ih =>
    rcases List.mem_cons.mp hz with rfl|ht
    · exact ⟨_,.step h q,nd,Nat.le_refl _⟩
    obtain ⟨b,hb,hn,hl⟩ := ih (List.nodup_cons.mp nd).2 ht
    exact ⟨b,hb,hn,by simp; omega⟩

theorem simplify_walk (p : Walk G x y a) :
    ∃ b, Walk G x y b ∧ (x::b).Nodup ∧ b.length ≤ a.length := by
  induction p with
  | stop => exact ⟨[],.stop _,by simp,Nat.le_refl _⟩
  | @step x y z l h _ ih =>
    obtain ⟨b,hb,hn,hl⟩ := ih
    by_cases hx : x ∈ y::b
    · obtain ⟨t,ht,hnd,hle⟩ := suffix hb hn hx
      exact ⟨t,ht,hnd,by simp; omega⟩
    · exact ⟨_,.step h hb,List.nodup_cons.mpr ⟨hx,hn⟩,by simpa⟩

theorem read_walk {U E : Type} {phys : E → U × U} {s t : U} {l : List E}
    (π : U → V) (p : Trail phys s t l)
    (sub : ∀ e ∈ l, (π (phys e).1,π (phys e).2) ∈ G) :
    (∃ a, Walk G (π s) (π t) a ∧ a.length = l.length) ∧
    (∃ b, Walk G (π t) (π s) b ∧ b.length = l.length) := by
  induction p with
  | stay => exact ⟨⟨[],.stop _,rfl⟩,⟨[],.stop _,rfl⟩⟩
  | step e =>
    have h := sub e List.mem_cons_self
    exact ⟨⟨_,.step (.inl h) (.stop _),rfl⟩,⟨_,.step (.inr h) (.stop _),rfl⟩⟩
  | flip _ ih => exact (ih sub).symm
  | join _ _ ih ij =>
    obtain ⟨⟨_,ha,ea⟩,⟨_,hc,ec⟩⟩ := ih (fun _ h => sub _ (List.mem_append_left _ h))
    obtain ⟨⟨_,hb,eb⟩,⟨_,hd,ed⟩⟩ := ij (fun _ h => sub _ (List.mem_append_right _ h))
    exact ⟨⟨_,ha.append hb,by simp [ea,eb]⟩,⟨_,hd.append hc,by simp [ec,ed,Nat.add_comm]⟩⟩

variable [DecidableEq V] {e : V × V} {k : Nat}

/-- A simple cycle is represented by a distinguished closing edge
and the rest of the cycle in traversal order. -/
def Cycle (G : List (V × V)) (e : V × V) (a : List V) :=
  e ∈ G ∧ Walk (avoid G [e]) e.1 e.2 a ∧ (e.1::a).Nodup ∧ 2 ≤ a.length

def Above (G : List (V × V)) (g : Nat) :=
  ∀ e a, Cycle G e a → g < a.length+1

theorem two_steps (hs : Simple G) (he : e ∈ G)
    (p : Walk (avoid G [e]) e.1 e.2 a) : 2 ≤ a.length := by
  obtain ⟨x,y⟩ := e
  change Walk _ x y a at p
  cases p with
  | stop => exact False.elim (hs.noLoops _ he rfl)
  | step h q =>
    cases q with
    | stop =>
      rcases h with h|h
      · exact False.elim ((avoid_iff.mp h).2 List.mem_cons_self)
      · exact False.elim (hs.noReverse _ he (avoid_iff.mp h).1)
    | step => simp

theorem detour (hs : Simple G) (hg : Above G (2*k)) (he : e ∈ G)
    (p : Walk (avoid G [e]) e.1 e.2 a) : 2*k ≤ a.length := by
  obtain ⟨b,hb,nd,hl⟩ := simplify_walk p
  have h := hg e b ⟨he,hb,nd,two_steps hs he hb⟩
  omega
end Girth
