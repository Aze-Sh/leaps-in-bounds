import Tail310
open Finset Z R2
namespace D310
set_option maxHeartbeats 550000
set_option maxRecDepth 16000
variable {A : M} {i j : P}


theorem ruleOut {k u t : ℕ} (f : Free A) (mass : total A=311)
    (c : G28.Clears k u t) (deg : d A i=k)
    (need : k+u+10*(28-k)+t<311)
    (adj : k=11→∀ j∈row A i,8≤d (tr A) j) : cost A i≠u := by
  intro weight
  obtain ⟨Y,h,clear⟩ := c
  obtain ⟨X,I,B,p,card,size,w1,label,lift,loads⟩ := G28.tag A f i
  have low (k11 : k=11) (x) (mx : x∈X) : 7≤load I B x := by
    rw [label] at mx
    obtain ⟨j,mj,rfl⟩ := mem_image.mp mx
    have a := loads j mj
    have b := adj k11 j mj
    omega
  obtain ⟨s,ms,r⟩ := h _ _ _ p (card.trans deg) size (w1.trans weight) low
  rw [label,lift] at r
  have z := clear s ms A f i deg Fin.castSucc (Fin.castSucc_injective _).injOn r
  have m := splitMass A i (row A i)
  rw [mass,occCost,weight,deg,show (row A i).card=k from deg] at m
  omega

theorem tenCap (c : G28.Clears 10 108 12) (f : Free A) (m : total A=311)
    (k : d A i=10) : cost A i≤107 := by
  have z := nonneg A (by decide) (by decide) f i
  rw [bill,money,R2.b,k] at z
  have := ruleOut f m c k (by decide) (by intro e;omega)
  omega

theorem elevenCap (c : G28.Clears 11 113 16) (f : Free A) (m : total A=311)
    (k : d A i=11) (l : ∀ j∈row A i,8≤d (tr A) j) : cost A i≤112 := by
  have z := nonneg A (by decide) (by decide) f i
  rw [bill,money,R2.b,k] at z
  have := ruleOut f m c k (by decide) (fun _=>l)
  omega

theorem twelveCap (c : G28.Clears 12 120 16) (d0 : G28.Clears 12 119 19)
    (f : Free A) (m : total A=311) (k : d A i=12) : cost A i≤118 := by
  have z := nonneg A (by decide) (by decide) f i
  rw [bill,money,R2.b,k] at z
  have first := ruleOut f m c k (by decide) (by intro e;omega)
  have second := ruleOut f m d0 k (by decide) (by intro e;omega)
  omega

theorem fromTables (x : G28.Clears 10 108 12) (y : G28.Clears 11 113 16)
    (u : G28.Clears 12 120 16) (v : G28.Clears 12 119 19) : Certificates :=
  fun _ f m=>⟨fun _=>tenCap x f m,fun _=>elevenCap y f m,fun _=>twelveCap u v f m⟩
#print axioms fromTables
end D310
