import VFTEmulators.WalkCells
namespace VFTEmulators.Stream
open Finset Live Length
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {d k Q : ℕ}

abbrev Ask (V : Type) (k : ℕ) := Group V k → History V → Bool
abbrev Seed (V : Type) (k Q : ℕ) := Group V k → Fin Q
abbrev Rule (k Q : ℕ) := Fin k → ℕ → Fin Q → Bool

def failAll {I : Type} (S : Finset I) (a : I → Fin d) :=
  decide (∀ i ∈ S, (a i).val ≠ 0)

def raw (b : ℕ) (t : Length.Tape V d k) : Ask V k :=
  fun a h => failAll (eligible a h b) (t a.2.2)

def quick (b : ℕ) (r : Rule k Q) (z : Seed V k Q) : Ask V k :=
  fun a h => r a.2.2 (total h a.1 b a.2.1.2 a.2.1.1 a.2.2.val) (z a)

def extras (ask : Ask V k) (h : History V) (e : Sym2 V) :=
  links fun x y => ∃ i, ask (e,(x,y),i) h = false

def act (X : Input V) (f : ℕ) (ask : Ask V k) (a : State V) (e : Sym2 V) :=
  if (Finder.capped (light X e) a.2 (orientation e).1 (orientation e).2 k f).1 then
    let h := a.1 ++ [e]
    (h,insert e a.2 ∪ extras ask h e)
  else a

def scan (X : Input V) (f : ℕ) (ask : Ask V k) :=
  (X.order.foldl (act X f ask) ([],∅)).2

theorem exact_extras (b : ℕ) (hd : 0 < d) (t : Length.Tape V d k) (h : History V) (e : Sym2 V) :
    extras (raw b t) h e =
      paths b k d (full hd t) h (orientation e).1 (orientation e).2 ∅ := by
  unfold extras paths
  rw [orient_eq]
  apply congrArg links
  funext x y
  apply propext
  simp only [raw,failAll,decide_eq_false_iff_not,not_forall,
    not_not,eligible,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨i,⟨a,p⟩,⟨rfl,hp⟩,hit⟩
    exact ⟨p.toList,hp,(readCoin hd t i _ _).trans hit⟩
  rintro ⟨p,c,hit⟩
  have le := c.2.2.1
  have lo : 2 ≤ p.length := by
    have m := c.2.2.2.1
    cases p with
    | nil => simp [chainEdges] at m
    | cons a p => cases p with
      | nil => simp [chainEdges] at m
      | cons => simp
  let i : Fin k := ⟨p.length-2,by omega⟩
  let w : List.Vector V (i.val+2) := ⟨p,by dsimp [i];omega⟩
  exact ⟨i,(e,w),⟨rfl,c⟩,(readCoin hd t i e w).symm.trans hit⟩

theorem raw_eq (X : Input V) (f b : ℕ) (hd : 0 < d) (t : Length.Tape V d k) :
    scan X f (raw b t) = Inter.prefixOnline X f k b d (full hd t) := by
  have eq : act X f (raw b t) = Inter.prefixTest X f k b d (full hd t) := by
    funext a e
    unfold act Inter.prefixTest
    dsimp only
    rw [exact_extras b hd]
  unfold scan Inter.prefixOnline
  rw [eq]

theorem safe (X : Input V) (f : ℕ) (ask : Ask V k) (pk : 0 < k) :
    Emulator X.G (scan X f ask) (undirected X.W) f (2*k-1) := by
  let B : Bonus V := fun h x y _ => extras ask h s(x,y)
  have le : 0 < 2*k := by positivity
  have aux (l : List (Sym2 V)) (inside : ∀ e ∈ l, e ∈ X.G) (a : State V) :
      l.foldl (act X f ask) a = l.foldl (cut_step X (2*k*f) k B) a := by
    induction l generalizing a with
    | nil => rfl
    | cons e l ih =>
      have he := inside e (by simp)
      rw [← orient_eq e] at he
      have ans := cutGate_iff (X := X) (H := a.2) (e := e) (f := 2*k*f) (k := k)
        (X.simple _ _ he)
      rw [Nat.mul_div_cancel_left _ le] at ans
      rw [List.foldl_cons,List.foldl_cons,ih (fun u m => inside u (List.mem_cons_of_mem _ m))]
      congr 1
      unfold act cut_step
      dsimp only [B]
      rw [orient_eq]
      split
      · rename_i yes
        rw [dite_eq_left (ans.mpr yes)]
      rename_i no
      rw [dite_eq_right (mt ans.mp no)]
  unfold scan
  rw [aux X.order (fun e => ((ordered X.G X.W).2.2 e).mp)]
  apply of_edges (by omega)
  intro F hF x y hx hy h
  have eq := Sym2.eq_iff.mp (orient_eq s(x,y))
  have ne : (orientation s(x,y)).1 ≠ (orientation s(x,y)).2 :=
    X.simple _ _ (by rw [orient_eq];exact h.2)
  have c := cut_cover (bonus := B) (f := 2*k*f) (X := X) (e := s(x,y)) pk h.2 ne X.order
    (((ordered X.G X.W).2.2 _).mpr h.2) ([],∅)
  rw [Nat.mul_div_cancel_left _ le] at c
  rcases eq with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [a,b] at c
  · exact c F hF hx hy
  exact c.rev (fun i j => congrArg X.W Sym2.eq_swap) F hF hx hy
end
end VFTEmulators.Stream
