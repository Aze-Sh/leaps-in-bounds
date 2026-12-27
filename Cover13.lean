import Seals13
open Finset F5
namespace K13
open Sharp (Linear Colors)
open Z (Pack)
set_option maxHeartbeats 2800000
variable {X I L : Finset V} {B : V → Finset V}

def mainPart (F : Family) := F.filter (fun u => 5 ≤ u.card)

theorem fromSeal {u : Bucket} {m : ℕ} (h : Pack X I B) (hx : X.card=12)
    (rep : Present 12 X (I.image B) u) (code : Seal m u) (n : (mainPart (I.image B)).card=m)
    (sub : L ⊆ I) (large : ∀ i ∈ L, 4 ≤ (B i).card) (lin : Linear L B) :
    L.card≤6 := by
  obtain ⟨f,hf,v⟩ := rep
  obtain ⟨a,b,good,C,g⟩ := code
  have high (x) (mx : x ∈ u) : 5 ≤ (rel f x).card := by
    rw [rel,card_image_of_injective _ hf.1,decSize]
    exact of_decide_eq_true (List.all_eq_true.mp good x mx)
  have eq : (u.map (rel f)).toFinset=mainPart (I.image B) := by
    apply eq_of_subset_of_card_le
    · intro y my
      obtain ⟨z,mz,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp my)
      exact mem_filter.mpr ⟨v z mz,high z mz⟩
    rw [F5.howMany hf a,b,n]
  have fits (i) (mi : i ∈ L) : ∃ z ∈ u ++ candidates 12 4 u, rel f z = B i := by
    have m := sub mi
    by_cases r : (B i).card=4
    · obtain ⟨x,mx,e⟩ := mkLabel hf hx (h.sub i m) r
      refine ⟨x,List.mem_append_right _ (List.mem_filter.mpr ⟨mx,?_⟩),e⟩
      apply List.all_eq_true.mpr
      intro y my
      rw [passOk hf.1,e]
      obtain ⟨j,mj,ej⟩ := mem_image.mp (v y my)
      have w := high _ my
      rw [← ej] at w ⊢
      exact h.meet _ m _ mj (by rintro rfl;omega)
    have z : B i ∈ mainPart (I.image B) :=
      mem_filter.mpr ⟨mem_image_of_mem _ m,by have := large _ mi;omega⟩
    rw [← eq] at z
    obtain ⟨x,mx,e⟩ := List.mem_map.mp (List.mem_toFinset.mp z)
    exact ⟨x,List.mem_append_left _ mx,e⟩
  simp only [Colors,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.any_eq_true,List.contains_iff] at g
  have pick (i) (mi : i ∈ L) : ∃ c ∈ C.toFinset, ∃ z ∈ c, rel f z = B i := by
    obtain ⟨z,mz,e⟩ := fits i mi
    obtain ⟨c,mc,mc'⟩ := g.2 _ mz
    exact ⟨c,List.mem_toFinset.mpr mc,z,mc',e⟩
  choose! grp mg ys using pick
  have bound : L.card ≤ C.toFinset.card := by
    apply card_le_card_of_injOn grp mg
    intro i mi j mj e
    by_contra ne
    obtain ⟨x,mx,ex⟩ := ys i mi
    obtain ⟨y,my,ey⟩ := ys j mj
    rw [← e] at my
    have t := g.1.2 _ (List.mem_toFinset.mp (mg i mi)) x mx y my
    have r := lin i mi j mj ne
    rw [← ex,← ey,rel,rel,← image_inter _ _ hf.1,card_image_of_injective _ hf.1,
      show decode 12 x ∩ decode 12 y = decode 12 (x &&& y) by ext z;simp [decode,Nat.testBit_and],F5.decSize] at r
    omega
  exact (bound.trans C.toFinset_card_le).trans g.1.1
#print axioms fromSeal
end K13
