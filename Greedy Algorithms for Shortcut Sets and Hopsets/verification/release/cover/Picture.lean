import RunState
namespace ShortcutRAM.Components
variable {G : Net} {V : List ℕ} {f : Labels} {p q : Book} {x y z i j : ℕ} {xs ys : List ℕ}
variable {c : Config} {m t : Mem} {es ds : List Edge} {n k a b l : ℕ} {rev : Bool}
open Cmd E

structure Pic where
  r2 : ℕ
  r3 : ℕ
  r4 : ℕ
  r8 : ℕ
  r10 : ℕ
  b1 : Labels
  b3 : Labels
  b4 : Labels
  b5 : Labels
  b6 : Labels
  b7 : Labels
  b8 : Labels
  b9 : Labels
  b10 : Labels
  b11 : Labels
  b12 : Labels
  b13 : Labels

def pic (m : Mem) : Pic :=
  ⟨rd m 0 2,rd m 0 3,rd m 0 4,rd m 0 8,rd m 0 10,rd m 1,rd m 3,rd m 4,rd m 5,rd m 6,rd m 7,rd m 8,rd m 9,rd m 10,rd m 11,rd m 12,rd m 13⟩

theorem rawbank (c : Config) (m : Mem) (b i x j : ℕ) :
    rd (wr c m b i x) j = if b%256=j%256 then
      modifyAt (rd m j) (word c i) (word c x) else rd m j := by
  funext y
  by_cases same : b%256=j%256 <;> simp [read_write,same,modifyAt]

theorem reg2 (c : Config) (m : Mem) (x : ℕ) :
    pic (wr c m 0 2 x) = {pic m with r2:=word c x} := by
  simp (config:={decide:=true}) only [pic,rawbank,modifyAt,show word c 2=2 from rfl,ite_true,ite_false]

theorem reg3 (c : Config) (m : Mem) (x : ℕ) :
    pic (wr c m 0 3 x) = {pic m with r3:=word c x} := by
  simp (config:={decide:=true}) only [pic,rawbank,modifyAt,show word c 3=3 from rfl,ite_true,ite_false]

theorem reg4 (c : Config) (m : Mem) (x : ℕ) :
    pic (wr c m 0 4 x) = {pic m with r4:=word c x} := by
  simp (config:={decide:=true}) only [pic,rawbank,modifyAt,show word c 4=4 from rfl,ite_true,ite_false]

theorem reg8 (c : Config) (m : Mem) (x : ℕ) :
    pic (wr c m 0 8 x) = {pic m with r8:=word c x} := by
  simp (config:={decide:=true}) only [pic,rawbank,modifyAt,show word c 8=8 from rfl,ite_true,ite_false]

theorem reg10 (c : Config) (m : Mem) (x : ℕ) :
    pic (wr c m 0 10 x) = {pic m with r10:=word c x} := by
  simp (config:={decide:=true}) only [pic,rawbank,modifyAt,show word c 10=10 from rfl,ite_true,ite_false]

theorem reg5 (c : Config) (m : Mem) (x : ℕ) :
    pic (wr c m 0 5 x) = pic m := by
  simp (config:={decide:=true}) only [pic,rawbank,modifyAt,show word c 5=5 from rfl,ite_true,ite_false]

theorem reg6 (c : Config) (m : Mem) (x : ℕ) :
    pic (wr c m 0 6 x) = pic m := by
  simp (config:={decide:=true}) only [pic,rawbank,modifyAt,show word c 6=6 from rfl,ite_true,ite_false]

theorem reg7 (c : Config) (m : Mem) (x : ℕ) :
    pic (wr c m 0 7 x) = pic m := by
  simp (config:={decide:=true}) only [pic,rawbank,modifyAt,show word c 7=7 from rfl,ite_true,ite_false]

theorem reg9 (c : Config) (m : Mem) (x : ℕ) :
    pic (wr c m 0 9 x) = pic m := by
  simp (config:={decide:=true}) only [pic,rawbank,modifyAt,show word c 9=9 from rfl,ite_true,ite_false]

theorem reg11 (c : Config) (m : Mem) (x : ℕ) :
    pic (wr c m 0 11 x) = pic m := by
  simp (config:={decide:=true}) only [pic,rawbank,modifyAt,show word c 11=11 from rfl,ite_true,ite_false]

theorem bank3 (c : Config) (m : Mem) (a x : ℕ) :
    pic (wr c m 3 a x) = {pic m with b3:=modifyAt (pic m).b3 (word c a) (word c x)} := by
  simp (config:={decide:=true}) only [pic,rawbank,ite_true,ite_false]

theorem bank4 (c : Config) (m : Mem) (a x : ℕ) :
    pic (wr c m 4 a x) = {pic m with b4:=modifyAt (pic m).b4 (word c a) (word c x)} := by
  simp (config:={decide:=true}) only [pic,rawbank,ite_true,ite_false]

theorem bank5 (c : Config) (m : Mem) (a x : ℕ) :
    pic (wr c m 5 a x) = {pic m with b5:=modifyAt (pic m).b5 (word c a) (word c x)} := by
  simp (config:={decide:=true}) only [pic,rawbank,ite_true,ite_false]

theorem bank6 (c : Config) (m : Mem) (a x : ℕ) :
    pic (wr c m 6 a x) = {pic m with b6:=modifyAt (pic m).b6 (word c a) (word c x)} := by
  simp (config:={decide:=true}) only [pic,rawbank,ite_true,ite_false]

theorem bank7 (c : Config) (m : Mem) (a x : ℕ) :
    pic (wr c m 7 a x) = {pic m with b7:=modifyAt (pic m).b7 (word c a) (word c x)} := by
  simp (config:={decide:=true}) only [pic,rawbank,ite_true,ite_false]

theorem bank8 (c : Config) (m : Mem) (a x : ℕ) :
    pic (wr c m 8 a x) = {pic m with b8:=modifyAt (pic m).b8 (word c a) (word c x)} := by
  simp (config:={decide:=true}) only [pic,rawbank,ite_true,ite_false]

theorem bank9 (c : Config) (m : Mem) (a x : ℕ) :
    pic (wr c m 9 a x) = {pic m with b9:=modifyAt (pic m).b9 (word c a) (word c x)} := by
  simp (config:={decide:=true}) only [pic,rawbank,ite_true,ite_false]

theorem bank10 (c : Config) (m : Mem) (a x : ℕ) :
    pic (wr c m 10 a x) = {pic m with b10:=modifyAt (pic m).b10 (word c a) (word c x)} := by
  simp (config:={decide:=true}) only [pic,rawbank,ite_true,ite_false]

theorem bank11 (c : Config) (m : Mem) (a x : ℕ) :
    pic (wr c m 11 a x) = {pic m with b11:=modifyAt (pic m).b11 (word c a) (word c x)} := by
  simp (config:={decide:=true}) only [pic,rawbank,ite_true,ite_false]

theorem bank12 (c : Config) (m : Mem) (a x : ℕ) :
    pic (wr c m 12 a x) = {pic m with b12:=modifyAt (pic m).b12 (word c a) (word c x)} := by
  simp (config:={decide:=true}) only [pic,rawbank,ite_true,ite_false]

theorem bank13 (c : Config) (m : Mem) (a x : ℕ) :
    pic (wr c m 13 a x) = {pic m with b13:=modifyAt (pic m).b13 (word c a) (word c x)} := by
  simp (config:={decide:=true}) only [pic,rawbank,ite_true,ite_false]

theorem hardware (c : Config) (m : Mem) (i : ℕ) (a : E) (h : i≤64) :
    act c (put i a) m = wr c m 0 i (a.eval c m) := by
  rw [put,store_act,E.eval,small_word c (v:=i) (by omega)]

theorem number_eval (h : (pic m).b1 2=k) (lo : k≤c.n) : number.eval c m=k := by
  change word c ((pic m).b1 2)=k
  rw [h,small_word c (by omega)]

end ShortcutRAM.Components
