import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
namespace BH.Sample

abbrev Network (V : Type) := V → V → ℝ → Prop
variable {V : Type}
inductive Route (G : Network V) : V → V → ℝ → List V → Prop where
| nil (x) : Route G x x 0 []
| cons {u v t w c l} : G u v w → Route G v t c l → Route G u t (w+c) (u::l)

def MinCost (G : Network V) (u v : V) (w : ℝ) : Prop :=
  (∃ l, Route G u v w l) ∧ ∀ c l, Route G u v c l → w ≤ c

def Added (G : Network V) (H : Finset (V × V)) : Network V :=
  fun u v w => G u v w ∨ ((u,v) ∈ H ∧ MinCost G u v w)

def Nonneg (G : Network V) := ∀ ⦃u v w⦄, G u v w → 0 ≤ w

variable {G : Network V} {u v t : V} {w c : ℝ} {l l' : List V}

theorem join (a : Route G u v w l) (b : Route G v t c l') : Route G u t (w+c) (l++l') := by
  induction a with
  | nil => simpa using b
  | cons e _ ih =>
    rw [add_assoc]
    exact .cons e (ih b)

theorem cut (a : Route G u t w (l++v::l')) :
    ∃ b d, Route G u v b l ∧ Route G v t d (v::l') ∧ w = b+d := by
  induction l generalizing u w with
  | nil =>
    cases a with
    | cons e p => exact ⟨0,_,.nil _,.cons e p,by simp⟩
  | cons x l ih =>
    cases a with
    | cons e p =>
      obtain ⟨b,d,hb,hd,rfl⟩ := ih p
      exact ⟨_,_,.cons e hb,hd,by rw [add_assoc]⟩

theorem nonneg (hg : Nonneg G) (a : Route G u v w l) : 0 ≤ w := by
  induction a with
  | nil => exact le_rfl
  | cons e _ ih => exact add_nonneg (hg e) ih

theorem simple (hg : Nonneg G) (p : Route G u t w l)
    (best : ∀ b q, Route G u t b q → b ≤ w → l.length ≤ q.length) : l.Nodup := by
  induction p with
  | nil => simp
  | @cons u v t x y l e p ih =>
    rw [List.nodup_cons]
    constructor
    · intro hm
      obtain ⟨s,r,rfl⟩ := List.mem_iff_append.mp hm
      obtain ⟨b,d,hb,hd,rfl⟩ := cut p
      have := best _ _ hd (by linarith [nonneg hg hb,hg e])
      simp at this
      omega
    · apply ih
      intro b q a ha
      have := best _ _ (.cons e a) (by linarith)
      simpa using this

theorem choose_simple (hg : Nonneg G) (hw : MinCost G u t w) :
    ∃ l, Route G u t w l ∧ l.Nodup := by
  classical
  have possible : ∃ m, ∃ l, Route G u t w l ∧ l.length = m := by
    obtain ⟨l,p⟩ := hw.1
    exact ⟨_,_,p,rfl⟩
  obtain ⟨l,p,hl⟩ := Nat.find_spec possible
  refine ⟨l,p,simple hg p ?_⟩
  intro b q a ha
  have := (hw.2 _ _ a).antisymm ha
  subst b
  rw [hl]
  exact Nat.find_min' possible ⟨_,a,rfl⟩

theorem lift (H : Finset (V × V)) (p : Route G u v w l) : Route (Added G H) u v w l := by
  induction p with
  | nil => exact .nil _
  | cons e _ ih => exact .cons (.inl e) ih

theorem splice {x y : V} {a b z : List V} {H : Finset (V × V)}
    (p : Route G u t w (a++x::(b++y::z))) (hw : MinCost G u t w) (he : (x,y) ∈ H) :
    Route (Added G H) u t w (a++x::y::z) ∧ ∃ e, MinCost G x y e := by
  obtain ⟨c,d,hc,hd,rfl⟩ := cut p
  obtain ⟨e,f,he',hf,rfl⟩ := cut (l:=x::b) (v:=y) (l':=z) hd
  have hm : MinCost G x y e := by
    refine ⟨⟨_,he'⟩,?_⟩
    intro q l hq
    linarith [hw.2 _ _ (join hc (join hq hf))]
  exact ⟨join (lift H hc) (.cons (.inr ⟨he,hm⟩) (lift H hf)),_,hm⟩


noncomputable def Valid (G : Network V) (T : Finset V) : Finset (V × V) := by
  classical
  exact (T ×ˢ T).filter (fun e => ∃ c, MinCost G e.1 e.2 c)

theorem bridge {x y : V} {a b z : List V} {T : Finset V}
    (p : Route G u t w (a++x::(b++y::z))) (hw : MinCost G u t w)
    (hx : x ∈ T) (hy : y ∈ T) : Route (Added G (Valid G T)) u t w (a++x::y::z) := by
  classical
  have s := (splice p hw (H:=T ×ˢ T) (Finset.mem_product.mpr ⟨hx,hy⟩)).2
  exact (splice p hw (H:=Valid G T) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,s⟩)).1

theorem via_sample {x y : V} {T : Finset V} {B : ℕ}
    (p : Route G u t w l) (hw : MinCost G u t w) (hl : 2*B ≤ l.length)
    (hx : x ∈ T) (hy : y ∈ T) (ha : x ∈ l.take B) (hz : y ∈ l.drop (l.length-B)) :
    ∃ q, Route (Added G (Valid G T)) u t w q ∧ q.length ≤ 2*B := by
  let pre := l.take (l.length-B)
  have heq : pre.take B = l.take B := by simp [pre,List.take_take,show min B (l.length-B) = B by omega]
  rw [← heq] at ha
  obtain ⟨a,b,hab⟩ := List.mem_iff_append.mp ha
  obtain ⟨z,r,hr⟩ := List.mem_iff_append.mp hz
  have len1 := congrArg List.length hab
  have len2 := congrArg List.length hr
  simp only [List.length_append,List.length_take,List.length_drop,List.length_cons] at len1 len2
  have eq : l = a ++ x :: ((b ++ pre.drop B ++ z) ++ y :: r) := by
    have H : l = (pre.take B ++ pre.drop B) ++ l.drop (l.length-B) := by
      rw [List.take_append_drop]
      exact (List.take_append_drop _ _).symm
    rw [H,hab,hr]
    simp [List.append_assoc]
  rw [eq] at p
  exact ⟨_,bridge p hw hx hy,by simp only [List.length_append,List.length_cons]; omega⟩

end BH.Sample
#print axioms BH.Sample.via_sample
