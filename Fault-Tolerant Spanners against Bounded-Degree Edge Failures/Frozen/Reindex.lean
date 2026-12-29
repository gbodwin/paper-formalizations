prelude
import MixedLaw
namespace Mixed
open JointCover Fabric Grid LocalGraph WalkMix
variable {A B U F : Type} [DecidableEq A] [DecidableEq B] [DecidableEq U] [DecidableEq F]
  {r W k c : Nat} {phys : F → U × U} {g : A → U × U} {l : List A}
  {S : U → Bool} {virt : B → U × U}

omit [DecidableEq B] [DecidableEq U] [DecidableEq A] in
theorem renamed {g : A → U × U} {k : B → U × U} (p : A → B)
    (he : ∀ e, k (p e) = g e) {x y : U} {l : List A} (hl : Trail g x y l) :
    Trail k x y (l.map p) := by
  induction hl with
  | stay => exact .stay _
  | step a => rw [← he]; exact .step (p a)
  | flip _ ih => exact .flip ih
  | join _ _ ih ih' => rw [List.map_append];exact .join ih ih'

theorem reindex (tag : A → B) (inj : ∀ a b, tag a = tag b → a=b)
    (eq : ∀ a, virt (tag a) = g a)
    (router : Router phys g S l W k c) :
    Router phys virt S (l.map tag) W k c := by
  intro ds hs hd
  obtain ⟨p,ok,hc,hb⟩ := router ds hs hd
  let label := fun z : F × List A => (z.1,z.2.map tag)
  refine ⟨p.map label,?_,?_,?_⟩
  · intro z hz
    obtain ⟨b,ht,rfl⟩ := List.mem_map.mp hz
    obtain ⟨ht,hl,he⟩ := ok b ht
    refine ⟨renamed tag eq ht,by simpa [label] using hl,?_⟩
    intro e hem
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hem
    exact List.mem_map_of_mem (he z hz)
  · intro e; rw [mapMass]; exact hc e
  · intro e
    rw [used,mjoin,mapMass]
    by_cases hi : ∃ a, tag a = e
    · obtain ⟨a,rfl⟩ := hi
      apply Nat.le_trans _ (hb a)
      rw [used,mjoin]
      apply mono;intro z _
      unfold label;simp only [mapMass]
      apply mono;intro w _
      by_cases hh : tag w = tag a
      · rw [inj w a hh];simp [hit]
      · simp [hit,hh]
    · have he (a : A) : tag a ≠ e := fun h => hi ⟨a,h⟩
      simp only [label,mapMass,hit,he,↓reduceIte,mconst,Nat.mul_zero,Nat.zero_le]

def width (W : Nat) := 2^((7*W).log2+1)
theorem widths (hw : 0 < W) : 7*W ≤ width W ∧ width W ≤ 14*W := by
  refine ⟨Nat.le_of_lt Nat.lt_log2_self,?_⟩
  rw [width,Nat.pow_succ]
  have := Nat.log2_self_le (show 7*W ≠ 0 by omega)
  omega

def tiny (hr : 0 < r) (h : r < 7*W) : Pad.Clusters Unit (V r) (width W) 1 :=
  ⟨fun _ => vs r,fun _ => nd _,fun _ => by simpa using hr,fun _ => by
    rw [LocalGraph.size,Nat.pow_one]
    exact Nat.le_trans (Nat.le_of_lt h) (widths (by omega)).1,⟨_,rfl⟩⟩

abbrev WireID := Wire Unit Pad.Word
abbrev Label {J : Type} (n : J → Nat) := Sigma fun j => E (n j) × Option WireID
variable {J : Type} {n : J → Nat}
def ends (v : ∀ j, V (n j) → U) (a : Label n) :=
  (v a.1 a.2.1.1,v a.1 a.2.1.2)
def large (j : J) (e : E (n j)) : Label n := ⟨j,e,none⟩
noncomputable def little (j : J) (hp : 0 < n j) (h : n j < 7*W) (a : WireID) :
    Label n := ⟨j,Pad.physical (tiny hp h) a,some a⟩
noncomputable def wires (W : Nat) (f : ClusterLaw.Draw n) (j : J) :=
  if hp : 0 < n j then
    if h : n j < 7*W then (Pad.links (tiny hp h) ()).map (little j hp h)
    else (graph (f j)).map (large j)
  else []

theorem big_inj (j : J) (x y : E (n j)) (h : large j x = large j y) : x=y :=
  congrArg Prod.fst (eq_of_heq (Sigma.mk.inj h).2)
theorem little_inj (j : J) (hp : 0 < n j) (h : n j < 7*W)
    (x y : WireID) (he : little j hp h x = little j hp h y) : x=y :=
  Option.some.inj (congrArg Prod.snd (eq_of_heq (Sigma.mk.inj he).2))

theorem distinct (f : ClusterLaw.Draw n) (j : J) : (wires W f j).Nodup := by
  unfold wires
  split
  · split
    · exact uniqMap (wires_unique _ _) (little_inj _ _ _)
    · exact uniqMap (simple _) (big_inj _)
  · exact .nil

theorem owner (f : ClusterLaw.Draw n) (j : J) (z : Label n) (hz : z ∈ wires W f j) : z.1=j := by
  unfold wires at hz
  split at hz
  · split at hz <;> obtain ⟨_,_,rfl⟩ := List.mem_map.mp hz <;> rfl
  · contradiction
end Mixed
