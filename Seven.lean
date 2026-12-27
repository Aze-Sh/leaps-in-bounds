import Eight
import SevenTest
open Finset
namespace Sharp
open Z (Pack weight load)
open F5 (binsOf rel decode candidates pop)
set_option maxHeartbeats 2000000
variable {X I L : Finset V} {B : V → Finset V}

theorem seven (h : Pack X I B) (hx : X.card=12) (sm : ∀ i ∈ I, (B i).card≤5)
    (pf : (I.filter fun i => (B i).card=5).card=12)
    (qf : 13 ≤ (I.filter fun i => (B i).card=4).card)
    (sub : L ⊆ I) (large : ∀ i ∈ L, 4 ≤ (B i).card) (lin : Linear L B) :
    L.card ≤ 6 := by
  obtain ⟨sy,_,p,q⟩ := F5.extracted h hx
  let P := binsOf I B 5
  let Q := binsOf I B 4
  have pc : P.card=12 := p.trans pf
  have qc : 13 ≤ Q.card := qf.trans q.ge
  obtain ⟨T,st,t⟩ := F5.star12 sy.p pc
  obtain ⟨s,ms,ps⟩ := F5.classify12 t
  obtain ⟨u,mu,f,hf,v⟩ := F5.pick12 _ ms sy.p pc (F5.presentMono ps st)
  obtain ⟨a,b,d⟩ := checked u mu
  have room := F5.startRoom hf sy.q sy.cross v
  have can : Q ⊆ ((candidates 12 4 u).map (rel f)).toFinset :=
    fun z mz => List.mem_toFinset.mpr (List.mem_map.mpr (room _ mz))
  have n := (card_le_card can).trans (List.toFinset_card_le _)
  rw [List.length_map] at n
  rcases d with d|⟨C,g⟩
  · omega
  have eq : (u.map (rel f)).toFinset=P := by
    apply eq_of_subset_of_card_le
    · intro y my
      obtain ⟨z,mz,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp my)
      exact v _ mz
    rw [F5.howMany hf a,b,pc]
  have fits (i) (mi : i ∈ L) : ∃ z ∈ u ++ candidates 12 4 u, rel f z = B i := by
    have m := sub mi
    rcases (show (B i).card=4 ∨ (B i).card=5 by have := large _ mi;have := sm _ m;omega) with r|r
    · obtain ⟨x,mx,e⟩ := room _ (mem_image_of_mem B (mem_filter.mpr ⟨m,r⟩))
      exact ⟨x,List.mem_append_right _ mx,e⟩
    · have z : B i ∈ P := mem_image_of_mem _ (mem_filter.mpr ⟨m,r⟩)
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
#print axioms seven
end Sharp