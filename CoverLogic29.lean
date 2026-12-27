import FirstFour29
import CoverAccept29
import Lower28
open Finset F5
open Z (Pack load)
namespace Cov29
set_option maxHeartbeats 5500000
set_option maxRecDepth 45000
variable {X I : Finset V} {B : V → Finset V} {F : Family} {db : Vault}

theorem weakReject {L j : ℕ} (hi : I.card=28) (l : ∀ x∈X,7≤load I B x)
    (test : weak L j) (v : Present 11 X (I.image B) (tile L)) : False := by
  obtain ⟨f,hf,p⟩ := v
  rw [weak] at test
  simp only [Bool.and_eq_true,decide_eq_true_eq] at test
  let a : Fin 11 := ⟨j,test.1.1⟩
  let o := (tile L).filter (fun y => !(y.testBit j))
  have ck : F5.FiniteList 11 o ∧ 22 ≤ o.length := by
    refine ⟨?_,test.2⟩
    rw [F5.FiniteList,Bool.and_eq_true,decide_eq_true_eq]
    exact test.1.2
  let x := f a
  have sub : (o.map (F5.rel f)).toFinset ⊆ (I.filter fun i => x ∉ B i).image B := by
    intro U mU
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mU)
    obtain ⟨m,r⟩ := List.mem_filter.mp my
    obtain ⟨i,mi,e⟩ := mem_image.mp (p y m)
    refine mem_image.mpr ⟨i,mem_filter.mpr ⟨mi,?_⟩,e⟩
    rw [e]
    intro yes
    obtain ⟨b,mb,eq⟩ := mem_image.mp yes
    obtain rfl : b=a := hf.1 eq
    have yb : y.testBit j = true := (mem_filter.mp mb).2
    simp [yb] at r
  have lim := (card_le_card sub).trans card_image_le
  rw [F5.howMany hf ck.1] at lim
  have tot := card_filter_add_card_filter_not (s:=I) (p:=fun i => x ∈ B i)
  change load I B x + (I.filter fun i => x ∉ B i).card=I.card at tot
  have ll : 7 ≤ load I B x := l _ (hf.2 _)
  omega


theorem qualify (hi : I.card=28) (l : ∀ x∈X,7≤load I B x)
    (c : Claim db X (I.image B)) : Listed 11 X (I.image B) (contents db) := by
  rcases c with h|⟨t,j,b,p⟩
  · exact h
  exact False.elim (weakReject hi l b p)

def stratum (s : Bucket) := s.filter fun y => pop y 11 == 5
def seedTest (s : Bucket) :=
  F5.FiniteList 11 (stratum s) && decide (extraCount s 3 + 5 ≤ extraCount s 5)

theorem checkSeeds : ∀ s∈G28.union11,seedTest s = true := by
  have h : G28.union11.all seedTest = true := by decide +kernel
  exact List.all_eq_true.mp h

theorem smallBudget {s : Bucket} (ms : s∈G28.union11)
    (given : Present 11 X F s) :
    extraCount s 3 + 5 ≤ Fast.blocks F 5 := by
  obtain ⟨f,hf,p⟩ := given
  have t := checkSeeds _ ms
  rw [seedTest,Bool.and_eq_true,decide_eq_true_eq] at t
  have sub : ((stratum s).map (rel f)).toFinset ⊆ F.filter (fun y => y.card=5) := by
    intro y my
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp my)
    have q := List.mem_filter.mp mz
    refine mem_filter.mpr ⟨p z q.1,?_⟩
    rw [C29Bits.sizeRel hf.1]
    exact beq_iff_eq.mp q.2
  have lim := card_le_card sub
  rw [F5.howMany hf t.1] at lim
  exact t.2.trans lim

def CompletedFour (db : Vault) := ∀ s∈lev11_4, Done db s 24 false
def CompletedTriple (db : Vault) := ∀ s∈G28.union11, Done db s 0 true

theorem firstStage (d : Pass28.Data 11 X F) (p : 4≤Fast.blocks F 5):
    Listed 11 X F lev11_4 := by
  let A := F.filter (fun y => y.card=5)
  have u : A⊆F := filter_subset _ _
  have sub : fixed 11 5 X A :=
    ⟨d.size,fun x mx y my => d.ap _ (u mx) _ (u my),
      fun y my => ⟨d.sub y (u my),(mem_filter.mp my).2⟩⟩
  exact F5.listedMono (firstFour sub p) u

theorem secondStage (d : Pass28.Data 11 X F) (p : 5≤Fast.blocks F 5) :
    Listed 11 X F F5.seeds11 := by
  let A := F.filter (fun y => y.card=5)
  have u : A⊆F := filter_subset _ _
  have sub : fixed 11 5 X A :=
    ⟨d.size,fun x mx y my => d.ap _ (u mx) _ (u my),
      fun y my => ⟨d.sub y (u my),(mem_filter.mp my).2⟩⟩
  exact F5.listedMono (F5.classify11 ⟨sub,p,by simp⟩) u

theorem fromFour (all : CompletedFour db) (h : Pack X I B) (hx : X.card=11)
    (hi : I.card=28) (l : ∀ x∈X,7≤load I B x)
    (p : 4≤Fast.blocks (I.image B) 5) (q : 24≤Fast.blocks (I.image B) 4) :
    Listed 11 X (I.image B) (contents db) := by
  have d := G28.prep h hx
  obtain ⟨s,ms,z⟩ := firstStage d p
  exact qualify hi l (fromSeed (all s ms) d q (by simp) z)

theorem fromMore (all : CompletedTriple db) (c : Pass28.Cases)
    (h : Pack X I B) (hx : X.card=11) (hi : I.card=28) (l : ∀ x∈X,7≤load I B x)
    (shape :
      (Fast.blocks (I.image B) 5=5 ∧ Fast.blocks (I.image B) 4=22 ∧ Fast.blocks (I.image B) 3=1) ∨
      (Fast.blocks (I.image B) 5=6 ∧ Fast.blocks (I.image B) 4=20 ∧ Fast.blocks (I.image B) 3=2)) :
    Listed 11 X (I.image B) (contents db) := by
  have d := G28.prep h hx
  have p : 5 ≤ Fast.blocks (I.image B) 5 := by omega
  have old := secondStage d p
  have core : Listed 11 X (I.image B) G28.union11 := by
    rcases shape with case5|case6
    · exact Pass28.go d old (by omega) c.jobFive
    have six := Pass28.go d old (by omega) c.jobNext5
    have tail := Pass28.go d six (by omega) c.jobSix
    exact Pass28.go d tail (by omega) c.jobTriple
  obtain ⟨s,ms,z⟩ := core
  have t := smallBudget ms z
  exact qualify hi l (fromSeed (all s ms) d (Nat.zero_le _) (by intro;omega) z)

#print axioms fromFour
#print axioms fromMore
end Cov29
