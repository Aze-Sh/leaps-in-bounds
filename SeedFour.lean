import Independent
open Finset F5
namespace Seed
set_option maxHeartbeats 2000000
variable {s : Bucket} {cat : Bins}
def Full (s : Bucket) := ∀ (S : Finset V) (P : Family), fixed 11 5 S P → P.card=4 →
  Present 11 S P s → Listed 11 S P lev11_4

theorem grow (l : List Link) (len : s.length<4)
    (t : arcs 11 s cat (nexts 11 false s) l)
    (good : ∀ v ∈ cat, Full v) : Full s := by
  intro S F h c q
  obtain ⟨f,hf,pf⟩ := q
  have sz : (s.map (rel f)).toFinset.card < F.card := by
    have g := List.toFinset_card_le (s.map (rel f))
    rw [List.length_map] at g
    exact lt_of_le_of_lt g (lt_of_lt_of_le len c.ge)
  obtain ⟨u,mu,ne⟩ := exists_mem_notMem_of_card_lt_card sz
  obtain ⟨x,mx,e⟩ := mkLabel hf h.1 (h.2.2 _ mu).1 (h.2.2 _ mu).2
  have p : already f F (x::s) := by
    intro y my
    rcases List.mem_cons.mp my with rfl|a
    · rwa [e]
    exact pf _ a
  have a : allowed 11 false s x = true := by simp [allowed]
  have yes : x ∈ nexts 11 false s :=
    List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨mx,List.all_eq_true.mpr (fun y my =>
      (passOk hf.1 x y).mpr (by
        rw [e]
        exact h.2.1 _ mu _ (pf _ my) (fun eq => ne (List.mem_toFinset.mpr (List.mem_map.mpr ⟨y,my,eq.symm⟩)))))⟩,a⟩
  obtain ⟨w,ok⟩ := nextOk t x yes
  obtain ⟨v,mv,k⟩ := moveOk hf p ok
  exact good _ mv _ _ h c k


theorem cover4 : ∀ s ∈ lev11_4, Full s := fun _ m _ _ _ _ h => ⟨_,m,h⟩
theorem cover3 : ∀ s ∈ lev11_3, Full s := by
  intro s h
  simp only [lev11_3,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact grow move11_3_0 (by decide) chkmove11_3_0 cover4
  · exact grow move11_3_1 (by decide) chkmove11_3_1 cover4
  · exact grow move11_3_2 (by decide) chkmove11_3_2 cover4
  · exact grow move11_3_3 (by decide) chkmove11_3_3 cover4
  · exact grow move11_3_4 (by decide) chkmove11_3_4 cover4
  · exact grow move11_3_5 (by decide) chkmove11_3_5 cover4
  · exact grow move11_3_6 (by decide) chkmove11_3_6 cover4
theorem cover2 : ∀ s ∈ lev11_2, Full s := by
  intro s h
  simp only [lev11_2,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact grow move11_2_0 (by decide) chkmove11_2_0 cover3
  · exact grow move11_2_1 (by decide) chkmove11_2_1 cover3
  · exact grow move11_2_2 (by decide) chkmove11_2_2 cover3
theorem cover1 : ∀ s ∈ lev11_1, Full s := by
  intro s h
  simp only [lev11_1,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact grow move11_1_0 (by decide) chkmove11_1_0 cover2
theorem cover0 : ∀ s ∈ lev11_0, Full s := by
  intro s h
  simp only [lev11_0,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact grow move11_0_0 (by decide) chkmove11_0_0 cover1
theorem classify {S : Finset V} {P : Family} (h : fixed 11 5 S P) (c : P.card=4) :
    Listed 11 S P lev11_4 := by
  obtain ⟨f,hf⟩ := startLabels h.1
  exact cover0 [] (by simp [lev11_0]) S P h c ⟨f,hf,by simp⟩
#print axioms classify
end Seed
