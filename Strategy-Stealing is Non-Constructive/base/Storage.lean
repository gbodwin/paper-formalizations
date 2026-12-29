import Counterexample
namespace Steal
open DFS
namespace Storage

/- Width of a packed DFS stack. Each configuration uses two status bits
in addition to the counted slots. A slot accommodates a move name and
two control bits. Positions include the delimiters of their lists. -/
variable {X S : Type}
def items (u : X → Nat) (xs : List X) := (xs.map (fun i => 1 + u i)).sum
theorem itemBound (u : X → Nat) (xs : List X) (B : Nat) (h : ∀ i, u i ≤ B) :
    items u xs ≤ xs.length*(B+2) :=
  Code.sumBound xs _ _ (fun x => by have := h x; omega)

def frameBits (u : X → Nat) (z : S → Nat) (f : Frame S X) :=
  z f.1 + u f.2.1 + items u f.2.2 + 2
def cmdBits (u : X → Nat) (z : S → Nat) : Cmd S X → Nat
| .visit s => z s + 2
| .seek s xs => z s + items u xs + 3
| .ret (_,none) => 4
| .ret (_,some i) => 4 + u i
def bits (u : X → Nat) (z : S → Nat) (c : Config S X) :=
  (c.2.map (frameBits u z)).sum + cmdBits u z c.1 + 2

theorem bitBound (g : Rules S X) (u : X → Nat) (z : S → Nat) (B : Nat)
    (h : ∀ i, u i ≤ B) (w : ∀ s, z s ≤ g.size s * (B+2)) (c : Config S X) :
    bits u z c ≤ space g c * (B+2) + 2 := by
  have st (k : Stack S X) :
      (k.map (frameBits u z)).sum ≤ (k.map (frame g)).sum * (B+2) := by
    induction k with
    | nil => simp
    | cons f k ih =>
      rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Nat.add_mul]
      apply Nat.add_le_add _ ih
      have := w f.1
      have := h f.2.1
      have := itemBound u f.2.2 B h
      unfold frameBits frame
      rw [Nat.add_mul,Nat.add_mul]
      omega
  rcases c with ⟨cmd,k⟩
  unfold bits space
  rw [Nat.add_mul]
  apply Nat.add_le_add_right
  apply Nat.add_le_add (st _)
  cases cmd with
  | visit s => have := w s; simp only [cmdBits,Nat.add_mul,Nat.one_mul]; omega
  | seek s xs =>
    have := w s
    have := itemBound u xs B h
    simp only [cmdBits,Nat.add_mul]; omega
  | ret a =>
    rcases a with ⟨v,_|i⟩
    · simp only [cmdBits]; omega
    · have := h i; simp only [cmdBits]; omega

theorem along {g : Rules S X} {cap : Nat} {x y : Config S X}
    (trace : Path g cap x y) (u : X → Nat) (z : S → Nat) (B : Nat)
    (h : ∀ i, u i ≤ B) (w : ∀ s, z s ≤ g.size s * (B+2)) :
    Checked g (fun c => bits u z c ≤ cap * (B+2)+2) x y := by
  apply inspect trace (fun _ => True) _ trivial (fun _ _ => trivial)
  intro cfg _ hcap
  exact Nat.le_trans (bitBound g u z B h w cfg)
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hcap) _)

open Compute Code Code.Tapes
def wireCost (q : Identical) (i : q.I) := (stream (q.u i)).length
def positionCost (q : Identical) (s : Position q.I) :=
  items (wireCost q) s.own + items (wireCost q) s.opp + items (wireCost q) s.free + 4

theorem stream_append (x y : List Nat) : stream (x++y) = stream x ++ stream y :=
  List.flatMap_append

theorem widthWire (q : Identical) (i : q.I) : wireCost q i ≤ len SMMMove q := by
  have h (xs : List q.I) (m : i ∈ xs) :
      wireCost q i ≤ (stream (xs.flatMap fun x => 8 :: q.u x)).length := by
    induction xs with
    | nil => contradiction
    | cons a xs ih =>
      rw [List.flatMap_cons,stream_append,List.length_append,stream_cons,List.length_append,
        List.length_cons]
      rcases List.mem_cons.mp m with rfl|m
      · unfold wireCost; omega
      · have := ih m; omega
  change _ ≤ (stream (encodePair q.u q.v q.xs q.C)).length
  unfold encodePair
  rw [stream_append,stream_append,List.length_append,List.length_append]
  have := h q.xs (q.cover i)
  omega

theorem positionBound (q : Identical) (s : Position q.I) :
    positionCost q s ≤ (mm q.C q.C).size s * (len SMMMove q+2) := by
  have := itemBound _ s.own _ (widthWire q)
  have := itemBound _ s.opp _ (widthWire q)
  have := itemBound _ s.free _ (widthWire q)
  simp only [positionCost,mm,load,Nat.add_mul]
  omega

def bound (B : Nat) := slotBound B * (B+2)+2

theorem outer (q : Identical) (s : Position q.I)
    (p : runWithin q.C q.C q.xs.length s) :
    Checked (mm q.C q.C)
      (fun c => bits (wireCost q) (positionCost q) c ≤ bound (len SMMMove q))
      (.visit s,[]) (.ret (solve (mm q.C q.C) q.xs.length s),[]) := by
  have b := smmBudget q
  unfold slots at b
  apply inspect p (fun _ => True) _ trivial (fun _ _ => trivial)
  intro c _ cap
  exact Nat.le_trans (bitBound _ _ _ _ (widthWire q) (positionBound q) c)
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _)

def orderWidth (q : Minimum) (i : Option (Fin q.n)) :=
  (stream [i.elim 0 (fun j => j.val+1)]).length

theorem mpStorage (q : Minimum) :
    ∃ i : Option (Fin q.n), MPMove.answers q [i.elim 0 (fun j => j.val+1)] ∧
      Checked (Order.game q.P)
        (fun c => bits (orderWidth q) (fun xs => items (orderWidth q) xs) c ≤
          bound (len MPMove q)) (.visit (elements q.n),[]) (.ret (true,some i),[]) := by
  have b := mpLen q
  simp [elements] at b
  have h (i : Option (Fin q.n)) : orderWidth q i ≤ len MPMove q := by
    cases i <;> simp [orderWidth,stream,Option.elim] <;> omega
  obtain ⟨cap,i,p,w⟩ := mpUpper q
  refine ⟨i,w,?_⟩
  apply inspect p (fun _ => True) _ trivial (fun _ _ => trivial)
  intro c _ hc
  have j := bitBound (Order.game q.P) _ (items (orderWidth q)) _ h
    (fun s => itemBound _ s _ h) c
  exact Nat.le_trans j (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (Nat.le_trans hc cap)) _)
end Storage
end Steal
