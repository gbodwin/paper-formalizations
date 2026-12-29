import VFTEmulators.FloodNode
namespace VFTEmulators.Overflow
open Finset
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 800000
open Node
variable {c : Spec}
local notation "V" => Node c
local notation "D" => c.d
local notation "F" => c.f

def X (c : Spec) := univ.image (@x c)
def Y (c : Spec) := univ.image (@y c)
def Ws (c : Spec) := univ.image (@w c)
def As (c : Spec) := univ.image (@a c)
def Rs (c : Spec) := univ.image (@r c)
def Ay (i : I c) := univ.image (fun j : Fin c.h => a (i.1,j))
def Ya (j : J c) := univ.image (fun i : Fin c.m => y (j.1,i))
def Ty (i : I c) := univ.image (t i)
def Tr (l : L c) := univ.image (fun i => t i l)
def hubs (c : Spec) := Ws c ∪ As c ∪ Rs c ∪ {u,v,z}
def near : V → Finset V
 | u => insert v (X c)
 | v => (As c ∪ Rs c ∪ Y c) ∪ {u,z}
 | z => insert v (X c)
 | x _ => Ws c ∪ {z,u}
 | y i => insert v (Ay i ∪ Ty i)
 | w _ => X c ∪ As c
 | a j => Ya j ∪ Ws c ∪ {v}
 | r l => insert v (Tr l)
 | t i l => {r l,y i}
 | iso _ => ∅
theorem nearMem {b e : V} (h : 0 < tag b e) : e ∈ near b := by
  cases b <;> cases e <;> simp [tag] at h <;>
    simp [near,X,Y,Ws,Rs,As,Ay,Ya,Ty,Tr] <;> grind
@[simp] theorem xsz (c : Spec) : (X c).card = c.d := by
  rw [X,card_image_of_injective _ (by intro i j h;simpa using h)]
  simp [I,Spec.d]
@[simp] theorem ysz (c : Spec) : (Y c).card = c.d := by
  rw [Y,card_image_of_injective _ (by intro i j h;simpa using h)]
  simp [I,Spec.d]
@[simp] theorem wsz (c : Spec) : (Ws c).card = c.p := by
  rw [Ws,card_image_of_injective _ (by intro i j h;simpa using h)]
  simp [K]
@[simp] theorem asz (c : Spec) : (As c).card = c.g*c.h := by
  rw [As,card_image_of_injective _ (by intro i j h;simpa using h)]
  simp [J]
@[simp] theorem rsz (c : Spec) : (Rs c).card = c.q := by
  rw [Rs,card_image_of_injective _ (by intro i j h;simpa using h)]
  simp [L]
@[simp] theorem aysz (i : I c) : (Ay i).card = c.h := by
  rw [Ay,card_image_of_injective _ (by intro i j h;simpa using h)];simp
@[simp] theorem yasz (j : J c) : (Ya j).card = c.m := by
  rw [Ya,card_image_of_injective _ (by intro i j h;simpa using h)];simp
@[simp] theorem tysz (i : I c) : (Ty i).card = c.q := by
  rw [Ty,card_image_of_injective _ (by intro i j h;simpa using h)];simp [L]
@[simp] theorem trsz (l : L c) : (Tr l).card = D := by
  rw [Tr,card_image_of_injective _ (by intro i j h;simpa using h)];simp [I,Spec.d]

end
end VFTEmulators.Overflow
