import Together5
open Finset Z R2
namespace F5
set_option maxHeartbeats 1500000
variable {X A U W : Finset V} {F : Family} {f : Fin 12 → V}

theorem relCard (hf : Labels X f) (x) : (rel f x).card = pop x 12 := by
  rw [rel,card_image_of_injective _ hf.1,decSize]
theorem relPair (hf : Labels X f) (x y) :
    (rel f x ∩ rel f y).card=pop (x &&& y) 12 := by
  have eq : decode 12 x ∩ decode 12 y=decode 12 (x &&& y) := by
    ext i;simp [decode,Nat.testBit_and]
  rw [rel,rel,← image_inter _ _ hf.1,card_image_of_injective _ hf.1,eq,decSize]

theorem labelA (c : X.card=12) (a : A ⊆ X) (sa : A.card=6) :
    ∃ f : Fin 12 → V, Labels X f ∧ rel f 4032=A := by
  obtain ⟨f,hf⟩ := startLabels c
  obtain ⟨x,mx,e⟩ := mkLabel hf c a sa
  obtain ⟨w,t⟩ := nextOk ac0 x mx
  have p : already f {A} [x] := by simp [already,e]
  obtain ⟨s,m,g,hg,v⟩ := moveOk hf p t
  simp only [List.mem_singleton] at m
  subst s
  exact ⟨g,hg,mem_singleton.mp (v _ (by simp))⟩

theorem labelAU (c : X.card=12) (a : A ⊆ X) (u : U ⊆ X) (sa : A.card=6)
    (su : U.card=4) (au : (U ∩ A).card=0) :
    ∃ f : Fin 12 → V, Labels X f ∧ rel f 4032=A ∧ rel f 15=U := by
  obtain ⟨f,hf,e⟩ := labelA c a sa
  obtain ⟨x,mx,d⟩ := mkLabel hf c u su
  have g : pop (x &&& 4032) 12 = 0 := by rw [← relPair hf,d,e,au]
  have m : x ∈ outside4 [4032] := by simp [outside4,candidates,pass,mx,g]
  obtain ⟨w,t⟩ := nextOk ac1 _ m
  have p : already f {A,U} [x,4032] := by simp [already,d,e]
  obtain ⟨s,ms,h,hh,v⟩ := moveOk hf p t
  simp only [List.mem_singleton] at ms
  subst s
  have ha : (rel h 4032).card=6 := (relCard hh _).trans (by decide)
  have hu : (rel h 15).card=4 := (relCard hh _).trans (by decide)
  refine ⟨h,hh,?_,?_⟩
  · have tmp := v 4032 (by simp)
    simp only [mem_insert,mem_singleton] at tmp
    exact tmp.resolve_right (by intro k;rw [k] at ha;omega)
  · have tmp := v 15 (by simp)
    simp only [mem_insert,mem_singleton] at tmp
    exact tmp.resolve_left (by intro k;rw [k] at hu;omega)

theorem labelAUW (c : X.card=12) (a : A ⊆ X) (u : U ⊆ X) (w : W ⊆ X)
    (sa : A.card=6) (su : U.card=4) (sw : W.card=4)
    (au : (U ∩ A).card=0) (aw : (W ∩ A).card=0) (wu : (W ∩ U).card ≤ 2) :
    Present 12 X {A,U,W} [51,15,4032] := by
  obtain ⟨f,hf,e,d⟩ := labelAU c a u sa su au
  obtain ⟨x,mx,k⟩ := mkLabel hf c w sw
  have g : pop (x &&& 4032) 12 = 0 := by rw [← relPair hf,k,e,aw]
  have j : pass 12 x 15 := (passOk hf.1 _ _).mpr (by rwa [k,d])
  have m : x ∈ outside4 [15,4032] := by simp [outside4,candidates,mx,j,show pass 12 x 4032 by simp [pass,g],g]
  obtain ⟨q,t⟩ := nextOk ac2 _ m
  have p : already f {A,U,W} [x,15,4032] := by simp [already,d,e,k]
  obtain ⟨s,ms,v⟩ := moveOk hf p t
  simp only [List.mem_singleton] at ms
  subst s
  exact v
end F5
