import Class11
open Finset F5
namespace Cov29
set_option maxHeartbeats 2200000
set_option maxRecDepth 22000
variable {n k : ℕ} {S : Finset V} {P Q F : Family} {f : Fin n → V} {b : Bool} {s p : Bucket} {cat : Bins}
def AllFour (b : Bool) (n : ℕ) (S : Finset V) (P : Family) :=
  fixed n 5 S P ∧ 4 ≤ P.card ∧ (b = true → ∃ x ∈ S, ∀ u ∈ P, x ∈ u)
def Complete4 (b : Bool) (n : ℕ) (cat : Bins) (s : Bucket) :=
   ∀ (S : Finset V) (P : Family), AllFour b n S P → Present n S P s → Listed n S P cat

theorem extend4 {roots : Bins} (l : List Link) (len : s.length < 4)
    (t : arcs n s cat (nexts n b s) l) (good : ∀ v ∈ cat, Complete4 b n roots v) :
    Complete4 b n roots s := by
  intro S F h q
  obtain ⟨f,hf,pf⟩ := q
  have sz : (s.map (rel f)).toFinset.card < F.card := by
    have g := List.toFinset_card_le (s.map (rel f))
    rw [List.length_map] at g
    exact lt_of_le_of_lt g (lt_of_lt_of_le len h.2.1)
  obtain ⟨u,mu,ne⟩ := exists_mem_notMem_of_card_lt_card sz
  obtain ⟨x,mx,e⟩ := mkLabel hf h.1.1 (h.1.2.2 _ mu).1 (h.1.2.2 _ mu).2
  have p : already f F (x::s) := by
    intro y my
    rcases List.mem_cons.mp my with rfl|a
    · rwa [e]
    exact pf _ a
  have a : allowed n b s x = true := by
    cases eq : b
    · simp [allowed]
    obtain ⟨v,mv,vh⟩ := h.2.2 eq
    obtain ⟨i,_,rfl⟩ := mem_image.mp (show v ∈ univ.image f by rw [whole hf h.1.1];exact mv)
    rw [allowed,Bool.or_eq_true]
    refine Or.inr (List.any_eq_true.mpr ⟨i,List.mem_finRange _,List.all_eq_true.mpr ?_⟩)
    intro y my
    have k := vh _ (p y my)
    obtain ⟨j,mj,ji⟩ := mem_image.mp k
    obtain rfl := hf.1 ji
    exact (mem_filter.mp mj).2
  have c : x ∈ nexts n b s :=
    List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨mx,List.all_eq_true.mpr (fun y my =>
      (passOk hf.1 x y).mpr (by
        rw [e]
        exact h.1.2.1 _ mu _ (pf _ my) (fun eq => ne (List.mem_toFinset.mpr (List.mem_map.mpr ⟨y,my,eq.symm⟩)))))⟩,a⟩
  obtain ⟨w,ok⟩ := nextOk t x c
  obtain ⟨v,mv,k⟩ := moveOk hf p ok
  exact good _ mv _ _ h k

theorem listedOfFour (g : Complete4 b n cat []) (a : AllFour b n S P) : Listed n S P cat := by
  obtain ⟨f,hf⟩ := startLabels a.1.1
  exact g _ _ a ⟨f,hf,by simp⟩

theorem first4 : ∀ s ∈ lev11_4, Complete4 false 11 lev11_4 s := fun s m _ _ _ p => ⟨s,m,p⟩
theorem first3 : ∀ s ∈ lev11_3, Complete4 false 11 lev11_4 s := by
  intro s h
  simp only [lev11_3,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact extend4 move11_3_0 (by decide) chkmove11_3_0 first4
  · exact extend4 move11_3_1 (by decide) chkmove11_3_1 first4
  · exact extend4 move11_3_2 (by decide) chkmove11_3_2 first4
  · exact extend4 move11_3_3 (by decide) chkmove11_3_3 first4
  · exact extend4 move11_3_4 (by decide) chkmove11_3_4 first4
  · exact extend4 move11_3_5 (by decide) chkmove11_3_5 first4
  · exact extend4 move11_3_6 (by decide) chkmove11_3_6 first4
theorem first2 : ∀ s ∈ lev11_2, Complete4 false 11 lev11_4 s := by
  intro s h
  simp only [lev11_2,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact extend4 move11_2_0 (by decide) chkmove11_2_0 first3
  · exact extend4 move11_2_1 (by decide) chkmove11_2_1 first3
  · exact extend4 move11_2_2 (by decide) chkmove11_2_2 first3
theorem first1 : ∀ s ∈ lev11_1, Complete4 false 11 lev11_4 s := by
  intro s h
  simp only [lev11_1,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact extend4 move11_1_0 (by decide) chkmove11_1_0 first2
theorem first0 : ∀ s ∈ lev11_0, Complete4 false 11 lev11_4 s := by
  intro s h
  simp only [lev11_0,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact extend4 move11_0_0 (by decide) chkmove11_0_0 first1
theorem firstFour {S : Finset V} {P : Family} (a : fixed 11 5 S P) (b : 4≤P.card) :
    Listed 11 S P lev11_4 := listedOfFour (first0 [] (by simp [lev11_0])) ⟨a,b,by simp⟩

#print axioms firstFour
end Cov29
