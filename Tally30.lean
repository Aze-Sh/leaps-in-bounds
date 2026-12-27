import TargetLists
import SmallEleven
import SeedFour
import PackedTree
open Finset Z R2
namespace Mark
open F5 (Family Bucket Bins Listed Present)
set_option maxHeartbeats 2200000
set_option maxRecDepth 8000
variable {X I : Finset V} {B : V → Finset V}
theorem count45 (h : Pack X I B) (cap : ∀ i ∈ I, (B i).card ≤ 5)
    (bot : ∀ i ∈ I, 4 ≤ (B i).card) :
    weight I B = 4*I.card + (I.filter fun i => (B i).card=5).card ∧
    weight I B + (I.filter fun i => (B i).card=4).card = 5*I.card := by
  have a := sum_congr (s₁:=I) rfl (f:=fun j => (B j).card)
    (g:=fun j => 4+if (B j).card=5 then 1 else 0) (by
      intro j mj;have := cap _ mj;have := bot _ mj;split <;> omega)
  have e := sum_congr (s₁:=I) rfl (f:=fun j => (B j).card+(if (B j).card=4 then 1 else 0))
    (g:=fun _ => 5) (by
      intro j mj;have := cap _ mj;have := bot _ mj;split <;> omega)
  rw [sum_add_distrib,sum_const,smul_eq_mul,← card_filter] at a e
  rw [Nat.mul_comm I.card] at a e
  exact ⟨a,e⟩

def Add (n : ℕ) (s : Bucket) (cat : Bins) : Prop :=
  ∀ (X I : Finset V) (B : V → Finset V) (j : V), Pack X I B → X.card=n → j ∈ I →
    (B j).card=3 → Present n X ((I.erase j).image B) s → Listed n X (I.image B) cat

theorem addOne {n} {s : Bucket} {cat : Bins} {t : Fast.TreeQ}
    (test : Fast.qOK n cat s (F5.candidates n 3 s) 1 t) : Add n s cat := by
  intro X I B j h k mj c rep
  obtain ⟨f,hf,p⟩ := rep
  obtain ⟨x,mx,ex⟩ := F5.mkLabel hf k (h.sub j mj) c
  have m : x ∈ F5.candidates n 3 s := by
    refine List.mem_filter.mpr ⟨mx,List.all_eq_true.mpr ?_⟩
    intro a ma
    obtain ⟨i,mi,e⟩ := mem_image.mp (p a ma)
    rw [F5.passOk hf.1,ex,← e]
    exact h.meet j mj _ (mem_erase.mp mi).2 (mem_erase.mp mi).1.symm
  have pk : F5.already f (I.image B) s :=
    fun y my => image_mono B (erase_subset _ _) (p y my)
  apply Fast.qSound (Q:={B j}) hf t _ _ (by simp) pk _ test
  · intro u mu v mv ne
    exact False.elim (ne ((mem_singleton.mp mu).trans (mem_singleton.mp mv).symm))
  · exact singleton_subset_iff.mpr (mem_image_of_mem B mj)
  intro y my
  exact ⟨x,m,ex.trans (mem_singleton.mp my).symm⟩

def lowTests (s : Bucket) :=
  (List.range 11).any fun j =>
    let o := s.filter (fun y => !(y.testBit j))
    F5.FiniteList 11 o && decide (23 ≤ o.length)
theorem lowReject (hi : I.card=29) (l : ∀ x ∈ X, 7 ≤ load I B x)
    {s : Bucket} (test : lowTests s) (v : Present 11 X (I.image B) s) : False := by
  obtain ⟨f,hf,p⟩ := v
  obtain ⟨j,mj,t⟩ := List.any_eq_true.mp test
  let a : Fin 11 := ⟨j,List.mem_range.mp mj⟩
  let o := s.filter (fun y => !(y.testBit j))
  have ck : F5.FiniteList 11 o ∧ 23 ≤ o.length := by
    change (F5.FiniteList 11 o && decide (23 ≤ o.length)) = true at t
    simpa only [Bool.and_eq_true,decide_eq_true_eq] using t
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
#print axioms lowReject
end Mark
