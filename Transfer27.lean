import Project27
import Fix12
import EightAny
open Finset Z R2
namespace G27
set_option maxHeartbeats 3200000

def up (j : Pt) : V := ⟨j.val,by omega⟩
def back (v : V) : Pt := ⟨v.val%27,by omega⟩
theorem projEq (x : Pt) : back (up x) = x := by
  ext; simp [up,back,Nat.mod_eq_of_lt x.isLt]
theorem inj : Function.Injective up := Function.LeftInverse.injective projEq
def liftB (B : Pt → Finset Pt) (j : V) := (B (back j)).image up
theorem liftOk (B : Pt → Finset Pt) (x : Pt) : liftB B (up x)=(B x).image up := by rw [liftB,projEq]
theorem liftMeet (B : Pt → Finset Pt) (i j : Pt) :
    (liftB B (up i) ∩ liftB B (up j)).card=(B i ∩ B j).card := by
  rw [liftOk,liftOk,← image_inter _ _ inj,card_image_of_injective _ inj]

theorem renumber {X I : Finset Pt} {B : Pt → Finset Pt} (h : Pack X I B) :
    Pack (X.image up) (I.image up) (liftB B) ∧
    weight (I.image up) (liftB B)=weight I B ∧
    (I.image up).image (liftB B)=I.image (fun i => (B i).image up) := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro i mi
    obtain ⟨j,mj,rfl⟩ := mem_image.mp mi
    rw [liftOk]
    exact image_subset_image (h.sub _ mj)
  · intro i mi j mj ne
    obtain ⟨a,ma,rfl⟩ := mem_image.mp mi
    obtain ⟨b,mb,rfl⟩ := mem_image.mp mj
    rw [liftMeet]
    exact h.meet _ ma _ mb (fun e => ne (congrArg up e))
  · unfold weight
    rw [sum_image inj.injOn]
    simp_rw [liftOk,card_image_of_injective _ inj]
  · rw [image_image]
    congr 1
    exact funext (liftOk B)

theorem noNine (c : Rated.Paths) : R4.NoNine := by
  intro X I B h hx hi w L sub size lin
  obtain ⟨f,v,_⟩ := renumber h
  have x := (card_image_of_injective _ inj).trans hx
  have y := (card_image_of_injective _ inj).trans hi
  obtain ⟨_,p,big⟩ := classify12 c f x y (v.trans w)
  obtain ⟨U,us,uc⟩ := exists_subset_card_eq (show 8≤L.card by omega)
  have ls := image_mono up (us.trans sub)
  have eq := (card_image_of_injective _ inj).trans uc
  have u : Sharp.Linear (U.image up) (liftB B) := by
    intro i mi j mj ne
    obtain ⟨a,ma,rfl⟩ := mem_image.mp mi
    obtain ⟨b,mb,rfl⟩ := mem_image.mp mj
    rw [liftMeet]
    exact lin _ (us ma) _ (us mb) (fun e => ne (congrArg up e))
  have four := Sharp.linearFour f x ls eq (fun _ m => big _ (ls m)) u
  have b := Sharp.eightAny f x (by omega) ls eq four u
  exact (show ¬ (10:ℕ)≤8 by decide) (p.trans b)
#print axioms noNine
end G27
