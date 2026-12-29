prelude
import Slices

namespace Moving
open JointCover Fabric Host Transfer Traces Ports
variable {V E X : Type} {R : V → V → Prop} {D G : List (V × V)}
  {x y : V} {l : List (V × V)} {q d k L C H : Nat}
theorem unit_arc (sym : ∀ x y, R x y → R y x)
    (h : Trail id x y l) (hv : ∀ a ∈ l, ValidArc R a)
    (hl : l.length ≤ 1) : (l = [] ∧ x = y) ∨ R x y ∨ (x = y ∧ l ≠ []) := by
  induction h with
  | stay => exact .inl ⟨rfl,rfl⟩
  | step a =>
    rcases hv a (by simp) with he|he
    · exact .inr (.inr ⟨he,by simp⟩)
    · exact .inr (.inl he)
  | flip _ ih =>
    rcases ih hv hl with ⟨h,e⟩|h|⟨e,h⟩
    · exact .inl ⟨h,e.symm⟩
    · exact .inr (.inl (sym _ _ h))
    · exact .inr (.inr ⟨e.symm,h⟩)
  | @join x y z p r hp hr ih ij =>
    have empty {a b : V} (ht : Trail (id : V × V → V × V) a b []) : a = b := by
      generalize he : ([] : List (V × V)) = t at ht
      induction ht with
      | stay => rfl
      | step => contradiction
      | flip _ ih => exact (ih he).symm
      | join _ _ ih ij =>
        obtain ⟨e,f⟩ := List.append_eq_nil_iff.mp he.symm
        exact (ih e.symm).trans (ij f.symm)
    rw [List.length_append] at hl
    by_cases hb : p = []
    · subst p
      obtain rfl := empty hp
      exact ij hv (by simpa using hl)
    · have ha : 0 < p.length := List.length_pos_iff.mpr hb
      have hz : r = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst r
      obtain rfl := empty hr
      rw [List.append_nil] at hv ⊢
      exact ih hv hl

variable [DecidableEq E] {F : List E} {gs : List (Gap E)}
  {A : List (Arc E)} {t : Pin E} {w : Arc E → Nat} {p : Code E}
theorem symmetry (v u : Node E) (h : Adj gs F v u) : Adj gs F u v := by
  refine ⟨Ne.symm h.1,?_⟩
  rcases h.2 with ⟨t,ht,hv,hu⟩|⟨t,ht,rfl,rfl⟩
  · exact .inl ⟨t,ht,hu,hv⟩
  · exact .inr ⟨opp t,ht,rfl,by simp [opp]⟩

def center (e : E) : Node E := .inl (e,false)
def both (e : E) (a : Arc E) := loadSide (center e) false a + loadSide (center e) true a

structure Pieces (gs : List (Gap E)) (F : List E) (A : List (Arc E))
    (X : List (Request E)) (Y : List E) : Prop where
  legal : ∀ a ∈ X, Legal F gs a
  sub : Y ⊆ F
  arms : ∀ s v, mass X (fun a => hit v (arm s a)) ≤ mass A (loadSide v s)
  matchLoad : ∀ e, mass Y (hit e) ≤ mass A (both e)
  count : ∀ w H, mass A (sep (Adj gs F) w H) =
    mass X (fun a => sep (Adj gs F) w H a.2) + mass Y (fun e => sep (Adj gs F) w H (pair e))

theorem split_requests (ha : Local (Adj gs F) 1 A) :
    ∃ X Y, Pieces gs F A X Y := by
  induction A with
  | nil => exact ⟨[],[],by constructor <;> simp⟩
  | cons a A ih =>
    obtain ⟨X,Y,h⟩ := ih (fun z hz => ha z (List.mem_cons_of_mem _ hz))
    obtain ⟨l,ht,hs,hl⟩ := ha a (by simp)
    by_cases he : a.1 = a.2
    · refine ⟨X,Y,h.legal,h.sub,?_,?_,?_⟩
      · intro s v; rw [mcons]; exact Nat.le_trans (h.arms s v) (Nat.le_add_left _ _)
      · intro e; rw [mcons]; exact Nat.le_trans (h.matchLoad e) (Nat.le_add_left _ _)
      · intro w H
        rw [mcons,h.count]
        obtain ⟨x,y⟩ := a
        change x = y at he
        rw [he,sep_self,Nat.zero_add]
    have adj : Adj gs F a.1 a.2 := by
      rcases unit_arc symmetry ht hs (by omega) with h|h|h
      · exact False.elim (he h.2)
      · exact h
      · exact False.elim (he h.1)
    rcases adj.2 with ⟨t,ht,h1,h2⟩|⟨t,ht,h1,h2⟩
    · refine ⟨(t,a)::X,Y,?_,h.sub,?_,?_,?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl|hz'
        · exact ⟨ht,by intro s; cases s; exact h1; exact h2⟩
        · exact h.legal z hz'
      · intro s v; rw [mcons,mcons]; exact Nat.add_le_add_left (h.arms s v) _
      · intro e; rw [mcons]; exact Nat.le_trans (h.matchLoad e) (Nat.le_add_left _ _)
      · intro w H; rw [mcons,mcons,h.count,Nat.add_assoc]
    · refine ⟨X,t.1::Y,h.legal,?_,?_,?_,?_⟩
      · intro e he
        rcases List.mem_cons.mp he with rfl|he'
        · exact ht
        · exact h.sub he'
      · intro s v; rw [mcons]; exact Nat.le_trans (h.arms s v) (Nat.le_add_left _ _)
      · intro e
        rw [mcons,mcons]
        apply Nat.add_le_add _ (h.matchLoad e)
        obtain ⟨r,i⟩ := t
        cases i <;> by_cases eq : r = e <;> simp [both,loadSide,center,hit,h1,h2,opp,eq]
      · intro w H
        rw [mcons,mcons,h.count]
        have heq : sep (Adj gs F) w H a = sep (Adj gs F) w H (pair t.1) := by
          obtain ⟨r,i⟩ := t
          obtain ⟨x,y⟩ := a
          simp only at h1 h2
          subst x y
          cases i
          · rfl
          · exact sep_sym _ _
        rw [heq,Nat.add_left_comm]
theorem center_cap (hn : F.Nodup) (h : Valid F d L C p) (hc : C < d)
    (e : E) : ∃ ns : List (Node E), ns.length ≤ 2*d ∧
      ∀ y, Adj (graph F d p) F (center e) y → y ∈ ns := by
  by_cases he : e ∈ F
  · let t : Pin E := (e,false)
    refine ⟨.inl (opp t) :: ((bag (graph F d p) t).erase (.inl t)),?_,?_⟩
    · rw [List.length_cons,List.length_erase_of_mem (mem_center.mpr rfl),bag_size]
      have := (pin_range (t := t) hn h he).2
      omega
    · intro y hy
      rcases hy.2 with ⟨u,_,hm,hv⟩|⟨u,_,hm,hv⟩
      · have eq : t = u := mem_center.mp hm
        subst u
        exact List.mem_cons.mpr (.inr ((List.mem_erase_of_ne (Ne.symm hy.1)).mpr hv))
      · have eq : t = u := Sum.inl.inj hm
        subst u
        exact List.mem_cons.mpr (.inl hv)
  · refine ⟨[],by simp,?_⟩
    intro y hy
    rcases hy.2 with ⟨u,hu,hm,_⟩|⟨u,hu,hm,_⟩
    · exact False.elim (he ((mem_center.mp hm).symm ▸ hu : (e,false).1 ∈ F))
    · have eq : (e,false) = u := Sum.inl.inj hm
      subst u
      exact False.elim (he hu)

theorem served_bound {G' : List (Arc E)} {J : List X} {g : X → Arc E} {K : Nat}
    (hr : Served F gs J g L K) (hl : 2*L ≤ H) (hg : Covers (Adj gs F) G')
    (hw : Cut (Adj gs F) H w) :
    mass J (fun j => sep (Adj gs F) w H (g j) * H) ≤ mass G' w * (4*K) := by
  obtain ⟨r,hr,hp,hc⟩ := hr
  have hs : ∀ e ∈ used r, ValidArc (Adj gs F) e := by
    intro e he
    obtain ⟨z,hz,hm⟩ := List.mem_flatMap.mp he
    exact (hp z hz).1.2 _ hm
  have hb (e : Arc E) : mass (used r) (physical e) * 1 ≤ 2*K := by
    unfold physical
    rw [mplus,Nat.mul_one,Nat.two_mul]
    exact Nat.add_le_add (hc e) (hc e.swap)
  have cut := cut_charge hw hg hs hb
  rw [Nat.mul_one] at cut
  rw [mscale]
  apply Nat.le_trans (sum_bound (g := g) (p := r) hl hr (fun j hj =>
    ⟨(hp j hj).1.1,(hp j hj).1.2,(hp j hj).2⟩))
  rw [show 4*K = 2*K*2 by omega,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ cut

/-- Scaled integral demands encode arbitrary rational amounts. We count all
ordered entries, even for symmetric demands represented in both directions. -/
def DegreeLC (R : V → V → Prop) [DecidableEq V] (h s K : Nat) :=
  ∀ q : Nat, 0 < q → ∀ D, DegreeUnit R q D → Local R h D →
    ∀ G, Covers R G → ∀ w, Cut R (s*h) w →
      mass D (sep R w (s*h)) * (s*h) ≤ q * (mass G w * K)

theorem port_expansion {N s : Nat} (hlen : 2*L ≤ s) (reg : Regular F gs N d (6*d))
    (sharp : ∀ e, ∃ ns : List (Node E), ns.length ≤ 3*d ∧ ∀ y, Adj gs F (center e) y → y ∈ ns)
    (hd : 0 < d) (hl : 2 ≤ L) (host : OneHop F gs d L C) :
    DegreeLC (Adj gs F) 1 s (4*(24+C)) := by
  intro q _ D hu ha G hg w hw
  obtain ⟨X,Y,h⟩ := split_requests ha
  let H := s*1
  let cost := fun a => sep (Adj gs F) w H a * H
  have hx : ∀ s v, mass X (fun a => hit v (arm s a)) ≤ q*(6*d) := by
    intro s v
    obtain ⟨ns,hb,hs⟩ := reg.2.2 v
    exact Nat.le_trans (h.arms s v) (Nat.le_trans (hu s v ns hs) (Nat.mul_le_mul_left _ hb))
  have hy : ∀ (_ : Bool) v, mass Y (fun e => hit v e) ≤ q*(6*d) := by
    intro _ v
    obtain ⟨ns,hb,hs⟩ := sharp v
    apply Nat.le_trans (h.matchLoad v)
    unfold both
    rw [mplus,show 6*d = 3*d + 3*d by omega,Nat.mul_add]
    exact Nat.add_le_add (Nat.le_trans (hu false _ ns hs) (Nat.mul_le_mul_left _ hb))
      (Nat.le_trans (hu true _ ns hs) (Nat.mul_le_mul_left _ hb))
  have hb : 0 < 6*d := by omega
  have hX : mass X (fun a => cost a.2) ≤ q*(mass G w*(4*24)) :=
    scale arm hb hx _ (fun l hsub hload =>
      served_bound (host.1 l (fun a ha => h.legal _ (hsub ha)) hload) (by unfold H; omega) hg hw)
  have hY : mass Y (fun e => cost (pair e)) ≤ q*(mass G w*(4*C)) :=
    scale (fun _ e => e) hb hy _ (fun l hsub hload =>
      served_bound (host.2 l (fun _ ha => h.sub (hsub ha)) (hload false)) (by unfold H; omega) hg hw)
  unfold cost at hX hY
  rw [mscale] at hX hY
  rw [h.count,Nat.add_mul,Nat.mul_add 4 24 C,Nat.mul_add (mass G w),Nat.mul_add q]
  exact Nat.add_le_add hX hY
end Moving
