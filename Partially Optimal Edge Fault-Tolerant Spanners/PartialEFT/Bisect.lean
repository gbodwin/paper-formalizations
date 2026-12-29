import PartialEFT.SplitCycle
import Mathlib.Data.Fintype.Option

namespace PartialEFT.Graph
open Finset
variable {E V : Type} [LinearOrder E] [DecidableEq V] (G : Graph V E) (H : Finset E)

def starAt (v : V) := H.filter fun e => G.left e = v ∨ G.right e = v

def deg (v : V) := (G.starAt H v).card

omit [LinearOrder E] in
theorem handshake [Fintype V] : ∑ v, G.deg H v = 2*H.card := by
  unfold deg starAt
  simp_rw [card_filter]
  rw [sum_comm]
  calc
    _ = ∑ _e ∈ H, 2 := by
      apply sum_congr rfl
      intro e _
      rw [← card_filter, show univ.filter (fun v => G.left e = v ∨ G.right e = v) =
        {G.left e, G.right e} from by ext v; simp [eq_comm]]
      simp [G.loopless e]
    _ = _ := by simp [mul_comm]

def halfEnd (v : V) (A : Finset E) (d : E) (x : V) : Option V :=
  if x = v ∧ d ∈ A then none else some x

theorem back (v : V) (A : Finset E) (d : E) (x : V) :
    (halfEnd v A d x).getD v = x := by
  unfold halfEnd
  split <;> simp_all

def bisect (v : V) (A : Finset E) : Graph (Option V) E where
  left e := halfEnd v A e (G.left e)
  right e := halfEnd v A e (G.right e)
  loopless e h := G.loopless e (by
    simpa only [back] using
      congrArg (fun x : Option V => x.getD v) h)
  simple e d h := by
    apply G.simple
    rcases h with ⟨l,r⟩|⟨l,r⟩
    · left
      simpa only [back] using And.intro (congrArg (fun x : Option V => x.getD v) l)
        (congrArg (fun x : Option V => x.getD v) r)
    · right
      simpa only [back] using And.intro (congrArg (fun x : Option V => x.getD v) l)
        (congrArg (fun x : Option V => x.getD v) r)

theorem bisect_project (v : V) (A : Finset E) :
    (G.bisect v A).Projects G (fun x => x.getD v) :=
  ⟨fun _ => back _ _ _ _,fun _ => back _ _ _ _⟩

theorem new_stars (v : V) (A : Finset E) (ha : A ⊆ G.starAt H v) :
    (G.bisect v A).starAt H none = A ∧
    (G.bisect v A).starAt H (some v) = G.starAt H v \ A ∧
    ∀ u, u ≠ v → (G.bisect v A).starAt H (some u) = G.starAt H u := by
  refine ⟨?_,?_,?_⟩
  · ext e
    by_cases m : e ∈ A
    · obtain ⟨i,j⟩ := mem_filter.mp (ha m)
      rcases j with l|r
      · simp [starAt,bisect,halfEnd,l,m,i]
      · simp [starAt,bisect,halfEnd,r,m,i]
    · simp [starAt,bisect,halfEnd,m]
  · ext e
    by_cases m : e ∈ A <;> simp [starAt,bisect,halfEnd,m]
  · intro u ne
    ext e
    unfold starAt
    rw [mem_filter,mem_filter]
    simp only [bisect,halfEnd]
    split_ifs <;> simp_all [Ne.symm ne]

/-- The fixed starting average is 2m/n, so the splitting threshold is 8m/n.
The witness records the actual equitable splits of the incident edges. -/
inductive Splits (H : Finset E) (n : ℕ) :
    {X : Type} → Graph X E → {Y : Type} → Graph Y E → Prop
  | refl {X : Type} (I : Graph X E) : Splits H n I I
  | step {X Y : Type} [DecidableEq X] {I : Graph X E} {J : Graph Y E}
      (v : X) (A : Finset E) (big : 8*H.card ≤ n*I.deg H v)
      (part : A ⊆ I.starAt H v) (half : A.card = I.deg H v / 2)
      (rest : Splits H n (I.bisect v A) J) : Splits H n I J

theorem Splits.projects {X Y : Type} {I : Graph X E} {J : Graph Y E} {n : ℕ}
    (h : Splits H n I J) : ∃ π, J.Projects I π := by
  induction h with
  | refl => exact ⟨id,fun _ => rfl,fun _ => rfl⟩
  | @step X Y _ K L v A _ _ _ _ ih =>
    obtain ⟨π,p⟩ := ih
    have b := K.bisect_project v A
    exact ⟨fun x => (π x).getD v, fun e => by rw [p.left]; exact b.left _,
      fun e => by rw [p.right]; exact b.right _⟩

end PartialEFT.Graph
