import Directed.Replace
namespace Directed.Program
open Finset Witness
variable {V J K : Type} [LinearOrder V] [Fintype V] [LinearOrder J] [Fintype J]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {G : V → V → Prop} {w d : J → V → K} {U : Finset V} {H : Finset (V × V)}
    {pair : J → V × V} {M B : K}

def levels (u f : V → K) := insert 0 (univ.image f ∪ univ.image fun x => f x + u x)
def menu (w d : J → V → K) :=
  (univ.sort (· ≤ ·) : List J).flatMap fun j =>
    ((levels (w j) (d j)).sort (· ≤ ·)).map (fun t => (j,t))

def accept (U : Finset V) (w d : J → V → K) (M : K) (H : Finset (V × V)) (p : J × K) :=
  decide (((hit U (w p.1) (d p.1) p.2).card:K)*H.card*M <
    2*mass U w*(covers H (d p.1) p.2).card)

omit [Fintype V] [LinearOrder J] [LinearOrder V] in
theorem positive (hm : 0 < M) {p : J × K} (e : accept U w d M H p) :
    (covers H (d p.1) p.2).Nonempty := by
  rw [accept,decide_eq_true_eq] at e
  by_contra h
  rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero,mul_zero] at e
  exact e.not_ge (by positivity)

omit [LinearOrder V] in
theorem menu_ok (valid : Valid G pair U w B) (hd : ∀ i, Label G (w i) (d i) (pair i).1 (pair i).2)
    (hw : 0 < mass U w) (hm : 0 < M) (hH : H.Nonempty)
    (hs : ∀ p ∈ H, M ≤ value d p.1 p.2) :
    ∃ p ∈ menu w d, accept U w d M H p := by
  obtain ⟨j,t,ht⟩ := pick valid hd hw hm H hH hs
  have eg : accept U w d M H (j,t) := decide_eq_true ht
  obtain ⟨p,hp⟩ := positive hm eg
  have h0 := (hd j).lo p.1 |>.trans (mem_filter.mp hp).2.1
  let S := levels (w j) (d j)
  let T := S.filter (· ≤ t)
  have he : T.Nonempty := ⟨0,mem_filter.mpr ⟨mem_insert_self _ _,h0⟩⟩
  let y := T.max' he
  obtain ⟨hy,hyt⟩ := mem_filter.mp (show y ∈ T from max'_mem T he)
  have eq {x : K} (hx : x ∈ S) : x ≤ y ↔ x ≤ t :=
    ⟨fun h => h.trans hyt,fun h => le_max' _ _ (mem_filter.mpr ⟨hx,h⟩)⟩
  have a (x) : d j x ≤ y ↔ d j x ≤ t := eq (by simp [S,levels])
  have b (x) : y < d j x ↔ t < d j x := by rw [← not_le,← not_le,a]
  have c (x) : y < d j x + w j x ↔ t < d j x + w j x := by
    rw [← not_le,← not_le,eq (show d j x+w j x ∈ S by simp [S,levels])]
  have h1 : hit U (w j) (d j) y = hit U (w j) (d j) t := by ext; simp [hit,a,c]
  have h2 : covers H (d j) y = covers H (d j) t := by ext; simp [covers,a,b]
  refine ⟨(j,y),List.mem_flatMap.mpr ⟨j,by simp,List.mem_map.mpr ⟨y,by simpa using hy,rfl⟩⟩,?_⟩
  simpa only [accept,h1,h2,decide_eq_true_eq] using ht

def chooseLevel (w d : J → V → K) (U : Finset V) (M : K) (H : Finset (V × V)) (coin : Bool) :=
  let L := menu w d
  (if coin then L.reverse else L).find? (accept U w d M H)

omit [LinearOrder V] in
theorem choose_spec (valid : Valid G pair U w B) (hd : ∀ i, Label G (w i) (d i) (pair i).1 (pair i).2)
    (hw : 0 < mass U w) (hm : 0 < M) (hH : H.Nonempty)
    (hs : ∀ p ∈ H, M ≤ value d p.1 p.2) (coin : Bool) :
    ∃ p, chooseLevel w d U M H coin = some p ∧ accept U w d M H p := by
  obtain ⟨p,hp,ha⟩ := menu_ok valid hd hw hm hH hs
  unfold chooseLevel
  let L := if coin then (menu w d).reverse else menu w d
  have h : p ∈ L := by unfold L; split <;> simpa using hp
  cases e : L.find? (accept U w d M H) with
  | none => exact (by simpa [ha] using List.find?_eq_none.mp e p h : False).elim
  | some q => exact ⟨q,rfl,List.find?_some e⟩
end Directed.Program
