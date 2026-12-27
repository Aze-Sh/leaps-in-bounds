import RouteFast
open Finset F5
namespace Fast
set_option maxHeartbeats 1500000
def blocks (F : Family) (k : ℕ) := (F.filter fun x => x.card=k).card
structure Data (X : Finset V) (F : Family) : Prop where
  size : X.card=12
  sub : ∀ x ∈ F, x ⊆ X
  ap : apart F
variable {X : Finset V} {F : Family} {cat out : Bins} {s : Bucket} {k n t : ℕ}

def Move (k n t : ℕ) (s : Bucket) (out : Bins) : Prop :=
  ∀ (X : Finset V) (F : Family), Data X F → t ≤ blocks F k →
  Present 12 X F s → Listed 12 X F out
theorem extendStep {tr : TreeQ}
    (size : (s.filter fun a => pop a 12 == k).length+n ≤ t)
    (proof : qOK 12 out s (candidates 12 k s) n tr) : Move k n t s out := by
  intro X F d m r
  obtain ⟨f,hf,p⟩ := r
  let Y := F.filter fun u => u.card=k
  let prev := (s.map (rel f)).toFinset
  have bound : (Y ∩ prev).card ≤ (s.filter fun a => pop a 12 == k).length := by
    have sub : Y ∩ prev ⊆ ((s.filter fun a => pop a 12 == k).map (rel f)).toFinset := by
      intro u mu
      obtain ⟨l,h⟩ := mem_inter.mp mu
      obtain ⟨a,ma,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
      have e := (mem_filter.mp l).2
      rw [rel,card_image_of_injective _ hf.1,decSize] at e
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨ma,beq_iff_eq.mpr e⟩,rfl⟩)
    simpa only [List.length_map] using (card_le_card sub).trans (List.toFinset_card_le _)
  change t ≤ Y.card at m
  obtain ⟨Q,h,c⟩ := exists_subset_card_eq (show n ≤ (Y \ prev).card by
    have := card_sdiff_add_card_inter Y prev;omega)
  have z (i) (mi : i ∈ Q) := mem_filter.mp (show i ∈ Y from (mem_sdiff.mp (h mi)).1)
  have fix : fixed 12 k X Q := ⟨d.size,fun i a j b => d.ap i (z _ a).1 j (z _ b).1,
    fun i mi => ⟨d.sub i (z _ mi).1,(z _ mi).2⟩⟩
  have room' : room f Q (candidates 12 k s) := by
    apply startRoom (P:=prev) hf fix
    · intro u mu v mv
      obtain ⟨a,ma,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mv)
      exact d.ap u (z _ mu).1 _ (p _ ma) (fun e => (mem_sdiff.mp (h mu)).2 (e.symm ▸
        (show rel f a ∈ prev from List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,ma,rfl⟩))))
    exact fun u mu => List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,mu,rfl⟩)
  exact qSound hf tr fix.2.1 (fun i mi => (z _ mi).1) c p room' proof

theorem go (d : Data X F) (old : Listed 12 X F cat) (m : t ≤ blocks F k)
    (proof : ∀ v ∈ cat, Move k n t v out) : Listed 12 X F out := by
  obtain ⟨v,mv,r⟩ := old
  exact proof _ mv _ _ d m r

theorem stop (h : Listed 12 X F []) : False := by obtain ⟨s,m,_⟩ := h; simp at m

theorem start (d : Data X F) : Listed 12 X F [[]] := by
  obtain ⟨f,hf⟩ := startLabels d.size
  exact ⟨[],by simp,f,hf,by simp⟩

theorem star (d : Data X F) (h : 11 ≤ blocks F 5) : Listed 12 X F stars12 := by
  let P := F.filter fun u => u.card=5
  change 11 ≤ P.card at h
  obtain ⟨x,mx,high⟩ : ∃ x ∈ X, 5 ≤ (P.filter fun u => x ∈ u).card := by
    by_contra! bad
    have a := sum_le_card_nsmul X (Z.load P id) 4 (fun x mx => Nat.le_of_lt_succ (bad _ mx))
    have b (u) (mu : u ∈ P) : (id u).card=5 := (mem_filter.mp mu).2
    rw [smul_eq_mul,d.size,Z.loadTotal (B:=id) (fun i mi => d.sub i (mem_filter.mp mi).1),Z.weight,sum_congr rfl b,
        sum_const,smul_eq_mul] at a
    omega
  have sub : P.filter (x ∈ ·) ⊆ F := (filter_subset _ _).trans (filter_subset _ _)
  have a : AllOf true 12 X (P.filter (x ∈ ·)) :=
    ⟨⟨d.size,fun i mi j mj => d.ap i (sub mi) j (sub mj),
      fun i mi => ⟨d.sub i (sub mi),(mem_filter.mp (mem_filter.mp mi).1).2⟩⟩,
      high,fun _ => ⟨x,mx,fun i mi => (mem_filter.mp mi).2⟩⟩
  exact listedMono (classify12 a) sub

theorem catalog12 (d : Data X F) (h : 12 ≤ blocks F 5) : Listed 12 X F base12 := by
  obtain ⟨P,sub,c⟩ := exists_subset_card_eq (show 12 ≤ (F.filter fun u => u.card=5).card from h)
  have vp : P ⊆ F := sub.trans (filter_subset _ _)
  have t : fixed 12 5 X P :=
    ⟨d.size,fun i mi j mj => d.ap i (vp mi) j (vp mj),
      fun i mi => ⟨d.sub i (vp mi),(mem_filter.mp (sub mi)).2⟩⟩
  obtain ⟨T,ss,cl⟩ := star12 t c
  obtain ⟨s,m,r⟩ := classify12 cl
  exact listedMono (pick12 _ m t c (presentMono r ss)) vp
end Fast
