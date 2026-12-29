import PartialEFT.Relations
namespace PartialEFT.Suzuki.Return

def Verified (start size : ℕ) : Prop :=
  ∀ i, start ≤ i → i < start+size → test book i = true

theorem block (a : ℕ) (h : ∀ j : Fin 16, test book (a+j.val) = true) : Verified a 16 := by
  intro i hi lim
  have e : test book (a+(i-a)) = true := h ⟨i-a,by omega⟩
  rwa [Nat.add_sub_of_le hi] at e

theorem joint {a n m : ℕ} (l : Verified a n) (r : Verified (a+n) m) : Verified a (n+m) := by
  intro i h k
  by_cases e : i < a+n
  · exact l i h e
  · exact r i (by omega) (by omega)

theorem seal0 : Verified 0 16 := block 0 (by decide +kernel)
theorem seal16 : Verified 16 16 := block 16 (by decide +kernel)
theorem seal32 : Verified 32 16 := block 32 (by decide +kernel)
theorem seal48 : Verified 48 16 := block 48 (by decide +kernel)
theorem seal64 : Verified 64 16 := block 64 (by decide +kernel)
theorem seal80 : Verified 80 16 := block 80 (by decide +kernel)
theorem seal96 : Verified 96 16 := block 96 (by decide +kernel)
theorem seal112 : Verified 112 16 := block 112 (by decide +kernel)
theorem seal128 : Verified 128 16 := block 128 (by decide +kernel)
theorem seal144 : Verified 144 16 := block 144 (by decide +kernel)
theorem seal160 : Verified 160 16 := block 160 (by decide +kernel)
theorem seal176 : Verified 176 16 := block 176 (by decide +kernel)
theorem seal192 : Verified 192 16 := block 192 (by decide +kernel)
theorem seal208 : Verified 208 16 := block 208 (by decide +kernel)
theorem seal224 : Verified 224 16 := block 224 (by decide +kernel)
theorem seal240 : Verified 240 16 := block 240 (by decide +kernel)
theorem seal256 : Verified 256 16 := block 256 (by decide +kernel)
theorem seal272 : Verified 272 16 := block 272 (by decide +kernel)
theorem seal288 : Verified 288 16 := block 288 (by decide +kernel)
theorem seal304 : Verified 304 16 := block 304 (by decide +kernel)
theorem seal320 : Verified 320 16 := block 320 (by decide +kernel)
theorem seal336 : Verified 336 16 := block 336 (by decide +kernel)
theorem seal352 : Verified 352 16 := block 352 (by decide +kernel)
theorem seal368 : Verified 368 16 := block 368 (by decide +kernel)
theorem seal384 : Verified 384 16 := block 384 (by decide +kernel)
theorem seal400 : Verified 400 16 := block 400 (by decide +kernel)
theorem seal416 : Verified 416 16 := block 416 (by decide +kernel)
theorem seal432 : Verified 432 16 := block 432 (by decide +kernel)
theorem seal448 : Verified 448 16 := block 448 (by decide +kernel)
theorem seal464 : Verified 464 16 := block 464 (by decide +kernel)
theorem seal480 : Verified 480 16 := block 480 (by decide +kernel)
theorem seal496 : Verified 496 16 := block 496 (by decide +kernel)
theorem seal512 : Verified 512 16 := block 512 (by decide +kernel)
theorem seal528 : Verified 528 16 := block 528 (by decide +kernel)
theorem seal544 : Verified 544 16 := block 544 (by decide +kernel)
theorem seal560 : Verified 560 16 := block 560 (by decide +kernel)
theorem seal576 : Verified 576 16 := block 576 (by decide +kernel)
theorem seal592 : Verified 592 16 := block 592 (by decide +kernel)
theorem seal608 : Verified 608 16 := block 608 (by decide +kernel)
theorem seal624 : Verified 624 16 := block 624 (by decide +kernel)
theorem seal640 : Verified 640 16 := block 640 (by decide +kernel)
theorem seal656 : Verified 656 16 := block 656 (by decide +kernel)
theorem seal672 : Verified 672 16 := block 672 (by decide +kernel)
theorem seal688 : Verified 688 16 := block 688 (by decide +kernel)
theorem seal704 : Verified 704 16 := block 704 (by decide +kernel)
theorem seal720 : Verified 720 16 := block 720 (by decide +kernel)
theorem seal736 : Verified 736 16 := block 736 (by decide +kernel)
theorem seal752 : Verified 752 16 := block 752 (by decide +kernel)
theorem seal768 : Verified 768 16 := block 768 (by decide +kernel)
theorem seal784 : Verified 784 16 := block 784 (by decide +kernel)
theorem seal800 : Verified 800 16 := block 800 (by decide +kernel)
theorem seal816 : Verified 816 16 := block 816 (by decide +kernel)
theorem seal832 : Verified 832 16 := block 832 (by decide +kernel)
theorem seal848 : Verified 848 16 := block 848 (by decide +kernel)
theorem seal864 : Verified 864 16 := block 864 (by decide +kernel)
theorem seal880 : Verified 880 16 := block 880 (by decide +kernel)
theorem seal896 : Verified 896 16 := block 896 (by decide +kernel)
theorem seal912 : Verified 912 16 := block 912 (by decide +kernel)
theorem seal928 : Verified 928 16 := block 928 (by decide +kernel)
theorem seal944 : Verified 944 16 := block 944 (by decide +kernel)
theorem seal960 : Verified 960 16 := block 960 (by decide +kernel)
theorem seal976 : Verified 976 16 := block 976 (by decide +kernel)
theorem seal992 : Verified 992 16 := block 992 (by decide +kernel)
theorem seal1008 : Verified 1008 16 := block 1008 (by decide +kernel)

theorem verified : Verified 0 1024 :=
  (joint (a := 0) (n := 512) (m := 512) (joint (a := 0) (n := 256) (m := 256) (joint (a := 0) (n := 128) (m := 128) (joint (a := 0) (n := 64) (m := 64) (joint (a := 0) (n := 32) (m := 32) (joint (a := 0) (n := 16) (m := 16) seal0 seal16) (joint (a := 32) (n := 16) (m := 16) seal32 seal48)) (joint (a := 64) (n := 32) (m := 32) (joint (a := 64) (n := 16) (m := 16) seal64 seal80) (joint (a := 96) (n := 16) (m := 16) seal96 seal112))) (joint (a := 128) (n := 64) (m := 64) (joint (a := 128) (n := 32) (m := 32) (joint (a := 128) (n := 16) (m := 16) seal128 seal144) (joint (a := 160) (n := 16) (m := 16) seal160 seal176)) (joint (a := 192) (n := 32) (m := 32) (joint (a := 192) (n := 16) (m := 16) seal192 seal208) (joint (a := 224) (n := 16) (m := 16) seal224 seal240)))) (joint (a := 256) (n := 128) (m := 128) (joint (a := 256) (n := 64) (m := 64) (joint (a := 256) (n := 32) (m := 32) (joint (a := 256) (n := 16) (m := 16) seal256 seal272) (joint (a := 288) (n := 16) (m := 16) seal288 seal304)) (joint (a := 320) (n := 32) (m := 32) (joint (a := 320) (n := 16) (m := 16) seal320 seal336) (joint (a := 352) (n := 16) (m := 16) seal352 seal368))) (joint (a := 384) (n := 64) (m := 64) (joint (a := 384) (n := 32) (m := 32) (joint (a := 384) (n := 16) (m := 16) seal384 seal400) (joint (a := 416) (n := 16) (m := 16) seal416 seal432)) (joint (a := 448) (n := 32) (m := 32) (joint (a := 448) (n := 16) (m := 16) seal448 seal464) (joint (a := 480) (n := 16) (m := 16) seal480 seal496))))) (joint (a := 512) (n := 256) (m := 256) (joint (a := 512) (n := 128) (m := 128) (joint (a := 512) (n := 64) (m := 64) (joint (a := 512) (n := 32) (m := 32) (joint (a := 512) (n := 16) (m := 16) seal512 seal528) (joint (a := 544) (n := 16) (m := 16) seal544 seal560)) (joint (a := 576) (n := 32) (m := 32) (joint (a := 576) (n := 16) (m := 16) seal576 seal592) (joint (a := 608) (n := 16) (m := 16) seal608 seal624))) (joint (a := 640) (n := 64) (m := 64) (joint (a := 640) (n := 32) (m := 32) (joint (a := 640) (n := 16) (m := 16) seal640 seal656) (joint (a := 672) (n := 16) (m := 16) seal672 seal688)) (joint (a := 704) (n := 32) (m := 32) (joint (a := 704) (n := 16) (m := 16) seal704 seal720) (joint (a := 736) (n := 16) (m := 16) seal736 seal752)))) (joint (a := 768) (n := 128) (m := 128) (joint (a := 768) (n := 64) (m := 64) (joint (a := 768) (n := 32) (m := 32) (joint (a := 768) (n := 16) (m := 16) seal768 seal784) (joint (a := 800) (n := 16) (m := 16) seal800 seal816)) (joint (a := 832) (n := 32) (m := 32) (joint (a := 832) (n := 16) (m := 16) seal832 seal848) (joint (a := 864) (n := 16) (m := 16) seal864 seal880))) (joint (a := 896) (n := 64) (m := 64) (joint (a := 896) (n := 32) (m := 32) (joint (a := 896) (n := 16) (m := 16) seal896 seal912) (joint (a := 928) (n := 16) (m := 16) seal928 seal944)) (joint (a := 960) (n := 32) (m := 32) (joint (a := 960) (n := 16) (m := 16) seal960 seal976) (joint (a := 992) (n := 16) (m := 16) seal992 seal1008))))))

end PartialEFT.Suzuki.Return
