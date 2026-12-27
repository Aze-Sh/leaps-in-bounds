import Fix6
open Finset Z R2
namespace F5
set_option maxHeartbeats 2000000

theorem mixEnd {X A U W v : Finset V} {F : Family}
    (sa : A.card=6) (su : U.card=4) (sw : W.card=4)
    (h : fixed 12 5 X F) (s : F.card=10)
    (g : ∀ b ∈ F, (b ∩ A).card=2 ∧ (b ∩ U).card ≤ 2 ∧ (b ∩ W).card ≤ 2)
    (mv : v ∈ F) {x : ℕ} (T : Search)
    (t : searchOK 12 [] [] (mixed5 [x,51,15,4032]) 9 T)
    (r : Present 12 X {v,A,U,W} [x,51,15,4032]) : False := by
  obtain ⟨f,hf,p⟩ := r
  have sv := (h.2.2 v mv).2
  have y : rel f 4032 = A := by
    have d := p 4032 (by simp)
    have ca : (rel f 4032).card=6 := (relCard hf _).trans (by decide)
    simp only [mem_insert,mem_singleton] at d
    rcases d with e|e|e|e <;> first | exact e | rw [e] at ca;omega
  have cl : (F.erase v).card=9 := by rw [card_erase_of_mem mv,s]
  have a : apart (F.erase v) :=
    fun j mj k mk => h.2.1 j (mem_erase.mp mj).2 k (mem_erase.mp mk).2
  have pool : room f (F.erase v) (mixed5 [x,51,15,4032]) := by
    intro b mb
    obtain ⟨ne,m⟩ := mem_erase.mp mb
    obtain ⟨z,mz,ez⟩ := mkLabel hf h.1 (h.2.2 b m).1 (h.2.2 b m).2
    obtain ⟨ca,cu,cw⟩ := g b m
    have eq : pop (z &&& 4032) 12=2 := by rw [← relPair hf,ez,y,ca]
    refine ⟨z,List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨mz,List.all_eq_true.mpr ?_⟩,
      by simp [eq]⟩,ez⟩
    intro j mj
    apply (passOk hf.1 z j).mpr
    rw [ez]
    have q := p j mj
    simp only [mem_insert,mem_singleton] at q
    rcases q with e|e|e|e <;> rw [e]
    · exact h.2.1 _ m _ mv ne
    · exact ca.le
    · exact cu
    · exact cw
  have u := searchSound hf T a (erase_subset _ _) cl (by simp [already]) pool t
  obtain ⟨j,mj,_⟩ := u
  simp at mj

theorem noMixed : NoMixed := by
  intro X A U W F c a u w sa su sw au aw wu h s g
  obtain ⟨f,hf,p⟩ := labelAUW c a u w sa su sw au aw wu
  have ca : (rel f 4032).card=6 := (relCard hf _).trans (by decide)
  have y : rel f 4032=A := by
    have q := p 4032 (by simp)
    simp only [mem_insert,mem_singleton] at q
    rcases q with e|e|e <;> first | exact e | rw [e] at ca;omega
  obtain ⟨v,mv⟩ := card_pos.mp (show 0 < F.card by omega)
  obtain ⟨x,mx,ex⟩ := mkLabel hf c (h.2.2 v mv).1 (h.2.2 v mv).2
  obtain ⟨va,vu,vw⟩ := g _ mv
  have e : pop (x &&& 4032) 12=2 := by rw [← relPair hf,ex,y,va]
  have m : x ∈ mixed5 [51,15,4032] := by
    refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨mx,List.all_eq_true.mpr ?_⟩,by simp [e]⟩
    intro j mj
    apply (passOk hf.1 x j).mpr
    rw [ex]
    have q := p j mj
    simp only [mem_insert,mem_singleton] at q
    rcases q with z|z|z <;> rw [z]
    · exact va.le
    · exact vu
    · exact vw
  obtain ⟨l,k⟩ := nextOk ac3 x m
  have inc : already f {v,A,U,W} [x,51,15,4032] := by
    intro j mj
    rcases List.mem_cons.mp mj with rfl|r
    · rw [ex];simp
    · exact mem_insert_of_mem (p j r)
  obtain ⟨t,mt,rep⟩ := moveOk hf inc k
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mt
  rcases mt with rfl|rfl
  · exact mixEnd sa su sw h s g mv (x:=213) _ forbid0 rep
  · exact mixEnd sa su sw h s g mv (x:=220) _ forbid1 rep
#print axioms noMixed
end F5
theorem zarankiewicz29_330 : Frozen29.Target := F5.almost F5.noMixed
#print axioms zarankiewicz29_330
#check zarankiewicz29_330
