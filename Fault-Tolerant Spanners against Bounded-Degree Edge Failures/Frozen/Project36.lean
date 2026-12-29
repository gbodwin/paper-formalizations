prelude
import Loops36
namespace Flow36
open JointCover Host Fabric
variable {V E : Type} {phys : E → V × V} {G : List E} {x y : V} {p : Path V E}

def edges (p : Path V E) := p.flatMap (fun a => a.tag.toList)

theorem nodes (ht : Chain phys G x y p) {a : Arc V E} (ha : a ∈ p) :
    Valid phys G a ∧ a.src ∈ vertices y p ∧ a.dst ∈ vertices y p := by
  induction ht with
  | nil => contradiction
  | cons hb hp ih =>
    rcases List.mem_cons.mp ha with rfl|h
    · exact ⟨hb,List.mem_cons_self,List.mem_cons_of_mem _ (start hp)⟩
    obtain ⟨h1,h2,h3⟩ := ih h
    exact ⟨h1,List.mem_cons_of_mem _ h2,List.mem_cons_of_mem _ h3⟩

theorem both (ht : Chain phys G x y p) {e : E} (he : e ∈ edges p) :
    (phys e).1 ∈ vertices y p ∧ (phys e).2 ∈ vertices y p := by
  obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp he
  obtain ⟨hv,hs,hd⟩ := nodes ht ha
  unfold Valid at hv
  cases eq : a.tag with
  | none => simp [eq] at h
  | some u =>
    simp [eq] at h
    subst u
    rw [eq] at hv
    rcases hv.2 with hu|hu
    · rw [hu];exact ⟨hs,hd⟩
    · rw [hu];exact ⟨hd,hs⟩

theorem project (ht : Chain phys G x y p) :
    Connects phys G p.length (x,y) (edges p) := by
  induction ht with
  | nil => exact ⟨.stay _,Nat.le_refl _,by simp [edges]⟩
  | @cons a p y ha hp ih =>
    unfold Valid at ha
    change Connects _ _ _ _ (a.tag.toList ++ edges p)
    cases eq : a.tag with
    | none =>
      rw [eq] at ha
      change a.src = a.dst at ha
      rw [ha]
      exact ⟨ih.1,Nat.le_succ_of_le ih.2.1,ih.2.2⟩
    | some e =>
      rw [eq] at ha
      obtain ⟨hm,he⟩ := ha
      have hs : Trail phys a.src a.dst [e] := by
        have h := Trail.step (ends := phys) e
        rcases he with he|he <;> rw [he] at h
        · exact h
        · exact .flip h
      refine ⟨.join hs ih.1,Nat.succ_le_succ ih.2.1,?_⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl|h
      · exact hm
      · exact ih.2.2 _ h

theorem noRepeat (ht : Chain phys G x y p) (hn : (vertices y p).Nodup) :
    (edges p).Nodup := by
  induction ht with
  | nil => exact .nil
  | @cons a p y ha hp ih =>
    obtain ⟨hx,hs⟩ := List.nodup_cons.mp hn
    change (a.tag.toList ++ edges p).Nodup
    cases eq : a.tag with
    | none => exact ih hs
    | some e =>
      refine List.nodup_cons.mpr ⟨?_,ih hs⟩
      intro he
      have hd := both hp he
      unfold Valid at ha
      rw [eq] at ha
      rcases ha.2 with h|h <;> rw [h] at hd
      · exact hx hd.1
      · exact hx hd.2

def result [DecidableEq V] (y : V) (p : Path V E) := edges (clean y p).1

theorem cleaned [DecidableEq V] (ht : Chain phys G x y p) :
    Connects phys G p.length (x,y) (result y p) ∧ (result y p).Nodup := by
  have h := erase_ok ht
  obtain ⟨hg,hl,hs⟩ := project h.chain
  exact ⟨⟨hg,Nat.le_trans hl h.shorter,hs⟩,noRepeat h.chain h.simple⟩

def cost [DecidableEq E] (e : E) (a : Arc V E) := mass a.tag.toList (hit e)

theorem same (p : Path V E) (w : Arc V E → Nat) : price p (fun _ => w) = mass p w := by
  induction p with
  | nil => rfl
  | cons a p ih => rw [price,mcons,ih]

theorem saving [DecidableEq V] [DecidableEq E] (ht : Chain phys G x y p) (e : E) :
    mass (result y p) (hit e) ≤ price p (fun _ => cost e) := by
  rw [same,(erase_ok ht).exactUses]
  unfold result edges
  rw [mjoin]
  exact Nat.le_add_right _ _
end Flow36
