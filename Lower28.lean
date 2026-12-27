import Terms28
import Map12to28
import RouteC
open Finset Z R2
namespace G28
open Pass28 (Cases Move Data go stop)
open F5 (Family Listed Present)
open Fast (blocks)
open Sharp (frequency freq hist)
set_option maxHeartbeats 3200000
set_option maxRecDepth 36000
variable {X I : Finset V} {B : V → Finset V}
theorem prep {n} (h : Pack X I B) (k : X.card=n) : Data n X (I.image B) := by
  refine ⟨k,?_,?_⟩
  · intro a ma
    obtain ⟨i,mi,rfl⟩ := mem_image.mp ma
    exact h.sub _ mi
  intro x mx y my ne
  obtain ⟨i,mi,rfl⟩ := mem_image.mp mx
  obtain ⟨j,mj,rfl⟩ := mem_image.mp my
  exact h.meet _ mi _ mj (fun e => ne (congrArg B e))

theorem basis10 (c : Cases) : Chart 10 108 G28.ten := by
  intro X I B h hx hi w _
  have sm := Sharp.tenEqEven h hx (by omega) (by omega)
  have full (i) (mi : i ∈ I) : (B i).card=4 := by
    by_contra ne
    have t := sum_lt_sum sm ⟨i,mi,lt_of_le_of_ne (sm i mi) ne⟩
    rw [sum_const,smul_eq_mul,hi] at t
    change weight I B < 27*4 at t
    omega
  have f4 : 27 ≤ blocks (I.image B) 4 := by
    rw [frequency h (by decide),freq,filter_true_of_mem full,hi]
  have d := prep h hx
  obtain ⟨x,mx,t⟩ : ∃ x ∈ X, 11 ≤ load I B x := by
    by_contra! no
    have z := sum_le_card_nsmul X (load I B) 10 (by intro y my;have := no y my;omega)
    rw [loadTotal h.sub,hx,w,smul_eq_mul] at z
    omega
  let J := I.filter (x ∈ B ·)
  have js : J ⊆ I := filter_subset _ _
  have inj : Set.InjOn B ↑J := by
    intro i mi j mj e
    by_contra ne
    have a := h.meet i (js mi) j (js mj) ne
    rw [← e,inter_self,full i (js mi)] at a
    omega
  let L := J.image B
  have sub : L ⊆ I.image B := image_mono B js
  have fix : F5.fixed 10 4 X L := by
    refine ⟨hx,fun _ m _ n => d.ap _ (sub m) _ (sub n),?_⟩
    intro v mv
    obtain ⟨i,mi,rfl⟩ := mem_image.mp mv
    exact ⟨h.sub _ (js mi),full i (js mi)⟩
  have large : 11 ≤ L.card := by unfold L;rw [card_image_of_injOn inj];exact t
  have star : ∃ y ∈ X, ∀ v ∈ L, y ∈ v := by
    refine ⟨x,mx,?_⟩
    intro u mu
    obtain ⟨j,mj,rfl⟩ := mem_image.mp mu
    exact (mem_filter.mp mj).2
  obtain ⟨f,hf⟩ := F5.startLabels hx
  have r := Anchor.start X L fix large star ⟨f,hf,by simp⟩
  exact go d (F5.listedMono r sub) f4 c.jobTen

theorem basis12 (z : ∀ v ∈ F5.base12, Fast.Move 4 15 15 v Fast.fifteen) : Chart 12 120 G28.twelve := by
  intro X I B h hx hi w _
  obtain ⟨p,q,_⟩ := full12 h hx hi w
  have d := hist h hx
  have f5 : 12 ≤ blocks (I.image B) 5 := by rw [frequency h (by decide),freq,p]
  have f4 : 15 ≤ blocks (I.image B) 4 := by rw [frequency h (by decide),freq,q]
  exact twelveLabels (Fast.go d (Fast.catalog12 d f5) f4 z)
#print axioms basis10
#print axioms basis12
end G28