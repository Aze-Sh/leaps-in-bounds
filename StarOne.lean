import End123
open Finset F5
namespace Anchor
set_option maxHeartbeats 1700000
def next (s : Bucket) := (candidates 10 4 s).filter (allowed 10 true s)
def Goal (cat : Bins) (s : Bucket) : Prop :=
  ∀ (S : Finset V) (P : Family), fixed 10 4 S P → 11 ≤ P.card →
    (∃ x ∈ S, ∀ u ∈ P, x ∈ u) → Present 10 S P s → Listed 10 S P cat
variable {s : Bucket} {cat : Bins}
theorem step {roots : Bins} (l : List Link) (len : s.length < 11)
    (t : arcs 10 s cat (next s) l) (good : ∀ v ∈ cat, Goal roots v) :
    Goal roots s := by
  intro S F g lg x0 q
  have h := And.intro g (And.intro lg x0)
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
  have a : allowed 10 true s x = true := by
    obtain ⟨v,mv,vh⟩ := x0
    obtain ⟨i,_,rfl⟩ := mem_image.mp (show v ∈ univ.image f by rw [whole hf h.1.1];exact mv)
    rw [allowed,Bool.or_eq_true]
    refine Or.inr (List.any_eq_true.mpr ⟨i,List.mem_finRange _,List.all_eq_true.mpr ?_⟩)
    intro y my
    have k := vh _ (p y my)
    obtain ⟨j,mj,ji⟩ := mem_image.mp k
    obtain rfl := hf.1 ji
    exact (mem_filter.mp mj).2
  have c : x ∈ next s :=
    List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨mx,List.all_eq_true.mpr (fun y my =>
      (passOk hf.1 x y).mpr (by
        rw [e]
        exact h.1.2.1 _ mu _ (pf _ my) (fun eq => ne (List.mem_toFinset.mpr (List.mem_map.mpr ⟨y,my,eq.symm⟩)))))⟩,a⟩
  obtain ⟨w,ok⟩ := nextOk t x c
  obtain ⟨v,mv,k⟩ := moveOk hf p ok
  exact good _ mv _ _ g lg x0 k


end Anchor
