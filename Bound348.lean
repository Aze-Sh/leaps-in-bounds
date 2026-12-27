import Lists348
import Balance348
import WideOutreach
open Finset Z R2
namespace Mark
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
def All11 : Prop := ∀ v ∈ k11, Wider.Avoid 11 8 v
def All12 : Prop := ∀ v ∈ k12, Wider.Avoid 12 11 v

theorem done11 (cases : Rows11) (outer : All11) : Excl11 := by
  intro A f m i k w l
  obtain ⟨g,inj⟩ := G30.chooseTag (show (row A i).card ≤ 29 from k.le.trans (by decide))
  let S := row A i
  let X := S.image g
  let B := G30.proj A S g
  let I := univ.erase i
  have h : Pack X I B := G30.projPack f (Subset.refl _) inj
  obtain ⟨D,pk,v,y,n⟩ := fixIndex h (by simp [I])
  have wt : weight univ D=120 :=
    v.trans ((G30.projWeight A i inj).trans ((occCost A i).trans w))
  have lo (x) (mx : x ∈ X) : 7 ≤ load univ D x := by
    rw [n]
    obtain ⟨j,mj,rfl⟩ := mem_image.mp mx
    have e : load I B (g j)+1 = d (tr A) j :=
      G30.colLoad (A:=A) (i:=i) (Subset.refl _) inj mj
    have := l j mj
    omega
  obtain ⟨s,ms,r⟩ := lists11 cases pk ((card_image_of_injOn inj).trans k) (by simp) wt lo
  rw [y] at r
  have z := outer s ms A f i k g inj r
  have t := splitMass A i (row A i)
  rw [occCost,w,k,m,show (row A i).card=11 from k] at t
  omega

theorem done12 (cases : Rows12) (outer : All12) : Excl12 := by
  intro A f m i k w
  obtain ⟨g,inj⟩ := G30.chooseTag (show (row A i).card ≤ 29 from k.le.trans (by decide))
  have h := G30.projPack (i:=i) f (Subset.refl _) inj
  obtain ⟨D,pk,v,y,_⟩ := fixIndex h (by simp)
  have wt : weight univ D=127 :=
    v.trans ((G30.projWeight A i inj).trans ((occCost A i).trans w))
  obtain ⟨s,ms,r⟩ := lists12 cases pk ((card_image_of_injOn inj).trans k) (by simp) wt
  rw [y] at r
  have z := outer s ms A f i k g inj r
  have t := splitMass A i (row A i)
  rw [occCost,w,k,m,show (row A i).card=12 from k] at t
  omega

theorem bound (x : Rows11) (y : Rows12) (a : All11) (b : All12) : ¬ ZGoal 30 3 349 :=
  finish (done11 x a) (done12 y b)
#print axioms bound
end Mark
