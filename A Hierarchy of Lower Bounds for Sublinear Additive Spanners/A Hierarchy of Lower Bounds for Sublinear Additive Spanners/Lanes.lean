import Hierarchy.StrictBalls
set_option autoImplicit false
open Hierarchy Hierarchy.Upper Finset
open scoped Classical
noncomputable section
namespace Lanes
def P (T : ℕ) := T*T
def D (T : ℕ) := P T*T
def L (T : ℕ) := P T+T
abbrev I (T : ℕ) := Fin (D T)
abbrev A (T : ℕ) := Fin (P T)
abbrev S (T : ℕ) := I T × I T
abbrev J (T : ℕ) := A T × Fin T
abbrev Lane (T : ℕ) := S T × J T
abbrev Core (T : ℕ) := Lane T × Fin (L T+1)
abbrev H (T : ℕ) := Fin (P T+1) ⊕ J T
abbrev Label (T : ℕ) := S T ⊕ (I T × J T) ⊕ (I T × H T)
abbrev V (T W : ℕ) := Core T ⊕ (Label T × Fin W)
variable {T W : ℕ}
def left (s : S T) : Label T := .inl s
def right (i : I T) (j : J T) : Label T := .inr (.inl (i,j))
def hub (g : I T) (h : H T) : Label T := .inr (.inr (g,h))
def leaf (u : Label T) (w : Fin W) : V T W := .inr (u,w)
def node (s : S T) (j : J T) (t : ℕ) : V T W :=
  .inl ((s,j),⟨min t (L T),by omega⟩)
inductive Link : V T W → V T W → Prop
  | up (s : S T) (j : J T) (t : ℕ) (h : t < L T) :
      Link (node s j t) (node s j (t+1))
  | start (s : S T) (j : J T) (w : Fin W) :
      Link (leaf (left s) w) (node s j 0)
  | stop (s : S T) (j : J T) (w : Fin W) :
      Link (node s j (L T)) (leaf (right s.2 j) w)
  | early (s : S T) (j : J T) (t : Fin (P T+1)) (w : Fin W) :
      Link (node s j t.val) (leaf (hub s.1 (.inl t)) w)
  | late (s : S T) (j : J T) (t : Fin T) (w : Fin W) :
      Link (node s j (P T+t.val+1)) (leaf (hub s.1 (.inr (j.1,t))) w)

theorem noLoop {x y : V T W} (h : Link x y) : x ≠ y := by
  cases h with
  | up s j t h =>
    simp [node,min_eq_left h.le,min_eq_left (show t+1 ≤ L T from h)]
  | _ => simp [leaf,node]

def G (T W : ℕ) : Graph (V T W) where
  adj x y := Link x y ∨ Link y x
  symm := Or.symm
  noLoop _ h := h.elim (fun e => noLoop e rfl) (fun e => noLoop e rfl)

theorem route (s : S T) (j : J T) (u v : Fin W) :
    Near (G T W) (leaf (left s) u) (leaf (right s.2 j) v) (L T+2) := by
  have p : ∀ t < L T, (G T W).adj (node s j t) (node s j (t+1)) :=
    fun t h => Or.inl (.up s j t h)
  exact ⟨_,Walk.join (Walk.join (Walk.step (Or.inl (Link.start s j u) : (G T W).adj _ _))
    (walk_line (node s j) p)) (Walk.step (Or.inl (Link.stop s j v) : (G T W).adj _ _)),by omega⟩

def paint (c : S T → J T → ℕ → ℕ) (f : S T → ℕ)
    (g : I T → J T → ℕ) (h : I T → H T → ℕ) : V T W → ℕ
  | .inl ((s,j),t) => c s j t.val
  | .inr (.inl s,_) => f s
  | .inr (.inr (.inl (i,j)),_) => g i j
  | .inr (.inr (.inr (i,t)),_) => h i t

theorem onNode {c : S T → J T → ℕ → ℕ} {f g h} {s : S T} {j : J T} {t : ℕ}
    (ht : t ≤ L T) : paint (W := W) c f g h (node s j t) = c s j t := by
  simp [node,paint,min_eq_left ht]

def Close (x y : ℕ) := y ≤ x+1 ∧ x ≤ y+1

def localSet (s : S T) (W : ℕ) : Finset (V T W) :=
  ((univ : Finset (I T × Fin W)).image fun z => leaf (left (s.1,z.1)) z.2) ∪
  ((univ : Finset (J T × Fin W)).image fun z => leaf (right s.2 z.1) z.2) ∪
  ((univ : Finset (H T × Fin W)).image fun z => leaf (hub s.1 z.1) z.2)

def depth (s : S T) : V T W → ℕ :=
  paint (fun r _ t => if r.1 = s.1 then t+1+(if r.2 = s.2 then 0 else 2) else L T+3)
    (fun r => if r.1 = s.1 then (if r.2 = s.2 then 0 else 2) else L T+4)
    (fun i _ => if i = s.2 then L T+2 else L T+4)
    (fun g h => if g = s.1 then (Sum.elim Fin.val (fun j => P T+j.2.val+1) h)+2 else L T+4)

theorem depth_link (s : S T) {x y : V T W} (h : Link x y) :
    Close (depth s x) (depth s y) := by
  unfold depth Close
  cases h with
  | up r j t ht =>
    rw [onNode ht.le,onNode ht]
    split_ifs <;> omega
  | early r j t w =>
    have h : t.val ≤ L T := by unfold L;omega
    rw [onNode h]
    simp only [leaf,hub,paint,Sum.elim_inl]
    split_ifs <;> omega
  | late r j t w =>
    have h : P T+t.val+1 ≤ L T := by unfold L;omega
    rw [onNode h]
    simp only [leaf,hub,paint,Sum.elim_inr]
    split_ifs <;> omega
  | start r j w =>
    rw [onNode (Nat.zero_le _)]
    simp only [leaf,left,paint]
    split_ifs <;> omega
  | stop r j w =>
    rw [onNode le_rfl]
    simp only [leaf,right,paint]
    split_ifs <;> omega

theorem strict (s : S T) (w : Fin W) {B : Finset (V T W)}
    (core : ∀ x : Core T, Sum.inl x ∉ B)
    (no : ∀ x ∈ localSet s W, x ∉ B) :
    ¬ Access (G T W) B (L T+3) (leaf (left s) w) := by
  rintro ⟨x,hx,n,p,hn⟩
  have l := p.lower (depth s) (fun _ _ e => Or.elim e (fun a => (depth_link s a).1)
    (fun a => (depth_link s a).2))
  have z : depth s (leaf (left s) w) = 0 := by simp [depth,leaf,left,paint]
  rw [z,zero_add] at l
  apply no x _ hx
  rcases x with c|⟨r|⟨i,j⟩|⟨g,h⟩,v⟩
  · exact (core c hx).elim
  · have eq : r.1 = s.1 := by
      simp only [depth,paint] at l
      split_ifs at l <;> first | assumption | omega
    exact mem_union_left _ (mem_union_left _ (mem_image.mpr
      ⟨(r.2,v),mem_univ _,by simp [leaf,left,← eq]⟩))
  · have eq : i = s.2 := by
      simp only [depth,paint] at l
      split_ifs at l <;> first | assumption | omega
    exact mem_union_left _ (mem_union_right _ (mem_image.mpr
      ⟨(j,v),mem_univ _,by simp [leaf,right,eq]⟩))
  · have eq : g = s.1 := by
      simp only [depth,paint] at l
      split_ifs at l <;> first | assumption | omega
    exact mem_union_right _ (mem_image.mpr ⟨(h,v),mem_univ _,by simp [leaf,hub,eq]⟩)
end Lanes
end
