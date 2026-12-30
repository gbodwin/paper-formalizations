import WingLinear
abbrev Bridge.Clean.Distance.Oracle36.Pair := Nat × Nat
set_option autoImplicit false
namespace Bridge.Clean.Distance.Oracle36
open scoped Classical
open Online Offline Offline.Oracle

variable {R : Type} {s : Scale R} {f : Pair → R} {G H A D l m : Arcs} {C : Costs Nat}
  {d e : Pair} {x y z n p b k : Nat} {r t : Pair → Arcs}

theorem visits (w : Path G x y l) (h : z ∈ l.map Prod.snd) :
    ∃ a b : Arcs, l=a++b ∧ Path G x z a ∧ Path G z y b ∧ a≠[] := by
  induction w with
  | nil => contradiction
  | step i j ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨[_],_,rfl,.step i (.nil _),j,by simp⟩
    obtain ⟨a,b,rfl,g,u,_⟩ := ih h
    exact ⟨_::a,b,rfl,.step i g,u,by simp⟩

theorem clean (v : Best C G x y l) : (x :: l.map Prod.snd).Nodup := by
  have w := v.1.1
  induction w with
  | nil => simp
  | @step x z y l i j ih =>
    have h : Best C G z y l := (show Best C G x y ([(x,z)]++l++[]) by simpa).middle (u:=[(x,z)]) (v:=[]) (.step i (.nil _)) j
      (.nil _)
    refine List.nodup_cons.mpr ⟨?_,ih h⟩
    intro mem
    obtain ⟨a,b,eq,g,u,ne⟩ := visits v.1.1 mem
    rw [eq] at v
    have le := v.1.2 _ (g.join (g.join u))
    have zero : C.le [] a := (C.wrap [] a a b).mp (by simpa using le)
    have short := v.2 b u (by simpa using (C.wrap [] a [] b).mpr zero)
    rw [List.length_append] at short
    exact ne (List.eq_nil_of_length_eq_zero (by omega))

theorem nodup (j : (l.map Prod.snd).Nodup) : l.Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨no,h⟩ := List.nodup_cons.mp j
    exact List.nodup_cons.mpr ⟨fun i => no (List.mem_map.mpr ⟨a,i,rfl⟩),ih h⟩

theorem permCost (u : DenseScale s) (f : Pair → R) (h : l.Perm m) :
    cost s f l=cost s f m := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact congrArg (s.add (f a)) ih
  | swap a b l =>
    change s.add (f b) (s.add (f a) _) = s.add (f a) (s.add (f b) _)
    rw [← s.assoc,u.comm (f b),s.assoc]
  | trans _ _ i j => exact i.trans j

theorem sumLe (h : ∀ d∈A, C.le (r d) (t d)) :
    C.le (A.flatMap r) (A.flatMap t) := by
  induction A with
  | nil => exact C.refl _
  | cons d A ih =>
    exact Costs.plus (h _ (.head _)) (ih (fun _ i => h _ (.tail _ i)))

theorem individual (h : ∀ d∈A, C.le (r d) (t d))
    (back : C.le (A.flatMap t) (A.flatMap r)) (i : d∈A) : C.le (t d) (r d) := by
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp i
  have left := sumLe (C:=C) (A:=a) (fun e j => h e (List.mem_append_left _ j))
  have right := sumLe (C:=C) (A:=b) (fun e j => h e (List.mem_append_right _ (.tail _ j)))
  apply (C.wrap _ _ (a.flatMap t) (b.flatMap t)).mp
  simp only [List.flatMap_append,List.flatMap_cons,← List.append_assoc] at back
  exact C.trans back (Costs.plus (Costs.plus left (C.refl _)) right)

end Bridge.Clean.Distance.Oracle36
