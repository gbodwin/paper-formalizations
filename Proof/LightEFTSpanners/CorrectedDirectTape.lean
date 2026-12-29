import LightEFTSpanners.CorrectedBinaryController

/-! Decode the rectangular source directly in candidate order. No
assignment table indexed by previously processed edges is needed.
The supplied label enumeration is the physical order of host rows.
Each symmetric pair is addressed by its unordered key. -/
namespace LightEFTSpanners.Raw.Binary
open Fair CorrectedVoting
variable {n b m : ℕ} {J : Type} [Fintype J] [DecidableEq J]

structure Tables (n : ℕ) where
  incidence : Mask n
  tree : Mask n

def decisions (f : ℕ) (row : Key n → Word b) : Mask n :=
  grid fun e => (toss f b).value (row e)

def directVisit (f : ℕ) (e : Key n) (H : Tables n) (rows : Fin m → Key n → Word b) :
    Visit n :=
  if get H.incidence (ends e).1 (ends e).2 then
    some (H.tree,List.ofFn fun i => decisions f (rows i)) else none

def direct (f : ℕ) (js : List J) (data : J → Tables n) :
    (l : List (Key n)) → TapeWords (Fin n) J m b l.length → List (Frame n) :=
  List.rec (motive := fun l => TapeWords (Fin n) J m b l.length → List (Frame n))
    (fun _ => [])
    (fun e _ tail x =>
      ⟨(ends e).1,(ends e).2,js.map fun j => directVisit f e (data j) (x 0 j)⟩ ::
        tail (fun i => x i.succ))

theorem decisions_eq (f : ℕ) (row : Key n → Word b) :
    decisions f row = flags ((draw (Fin n) f b).value row) := by
  change grid (fun e => (toss f b).value (row e)) =
    grid (BernoulliFlags.flags (BernoulliFlags.selected (fun e => (toss f b).value (row e))))
  rw [BernoulliFlags.flags_selected]

omit [Fintype J] in
theorem frames_congr (js : List J) (eligible : Key n → Finset J) (host : J → Finset (Key n))
    {a a' : Assignment (Fin n) J m} {l : List (Key n)} (h : ∀ e ∈ l, a e = a' e) :
    frames js eligible host a l = frames js eligible host a' l := by
  apply List.map_congr_left
  intro e he
  simp only [visits,h e he]

variable (js : List J) (eligible : Key n → Finset J) (host : J → Finset (Key n))
    (data : J → Tables n)
    (hi : ∀ j u v, get (data j).incidence u v = true ↔ j ∈ eligible s(u,v))
    (ht : ∀ j, (data j).tree = flags (host j))

include hi ht in
theorem direct_spec (f : ℕ) (l : List (Key n)) (hd : l.Nodup)
    (x : TapeWords (Fin n) J m b l.length) :
    direct f js data l x = frames js eligible host ((decode J f m b l).value x) l := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨hne,hd⟩ := List.nodup_cons.mp hd
    let y : TapeWords (Fin n) J m b l.length := fun i => x i.succ
    let a := (decode J f m b l).value y
    let a' := Function.update a e ((fresh (Fin n) J f m b).value (x 0))
    have hh : (decode J f m b (e::l)).value x = a' := rfl
    rw [hh]
    have hs : frames js eligible host a' l = frames js eligible host a l := by
      apply frames_congr
      intro d hm
      exact Function.update_of_ne (show d ≠ e by rintro rfl; contradiction) _ _
    change Frame.mk _ _ _ :: direct f js data l y = _ :: frames js eligible host a' l
    rw [hs,ih hd y]
    apply congrArg (· :: frames js eligible host a l)
    congr 1
    apply List.map_congr_left
    intro j _
    have hel := hi j (ends e).1 (ends e).2
    rw [ends_key] at hel
    simp only [directVisit,hel,ht,a',Function.update_self]
    split
    · simp only [List.map_ofFn]
      exact congrArg (fun z => some (flags (host j),z)) (congrArg List.ofFn
        (funext fun i => decisions_eq f (x 0 j i)))
    · rfl

end LightEFTSpanners.Raw.Binary
