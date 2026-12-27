import Out30
import Price
open Finset R2
namespace G30
open Z (Pack weight load row tr Free)
open F5 (V Family System fixed)
set_option maxHeartbeats 2200000
variable {S : Finset V} {n : ℕ}
def binsOf (I : Finset Pt) (B : Pt → Finset V) (k : ℕ) := (I.filter (fun i => (B i).card=k)).image B
variable {I : Finset Pt} {B : Pt → Finset V}

theorem extracted (h : Pack S I B) (c : S.card=n) :
    System S (binsOf I B 5) (binsOf I B 4) n ∧
    binsOf I B 5 ∪ binsOf I B 4 ⊆ I.image B ∧
    (binsOf I B 5).card=(I.filter (fun i => (B i).card=5)).card ∧
    (binsOf I B 4).card=(I.filter (fun i => (B i).card=4)).card := by
  have b (k : ℕ) (hk : 3 ≤ k) : fixed n k S (binsOf I B k) ∧
      (binsOf I B k).card=(I.filter (fun i => (B i).card=k)).card := by
    refine ⟨⟨c,?_,?_⟩,card_image_of_injOn ?_⟩
    · intro x mx y my ne
      obtain ⟨i,mi,rfl⟩ := mem_image.mp mx
      obtain ⟨j,mj,rfl⟩ := mem_image.mp my
      exact h.meet i (mem_filter.mp mi).1 j (mem_filter.mp mj).1 (fun e => ne (congrArg B e))
    · intro x mx
      obtain ⟨i,mi,rfl⟩ := mem_image.mp mx
      exact ⟨h.sub i (mem_filter.mp mi).1,(mem_filter.mp mi).2⟩
    · intro i mi j mj eq
      by_contra ne
      have g := h.meet i (mem_filter.mp mi).1 j (mem_filter.mp mj).1 ne
      rw [← eq,inter_self,(mem_filter.mp mi).2] at g
      omega
  obtain ⟨a,u⟩ := b 5 (by decide)
  obtain ⟨d,v⟩ := b 4 (by decide)
  refine ⟨⟨a,d,?_⟩,union_subset (image_mono B (filter_subset _ _)) (image_mono B (filter_subset _ _)),u,v⟩
  intro x mx y my
  obtain ⟨i,mi,rfl⟩ := mem_image.mp mx
  obtain ⟨j,mj,rfl⟩ := mem_image.mp my
  exact h.meet i (mem_filter.mp mi).1 j (mem_filter.mp mj).1
    (by rintro rfl;have := (mem_filter.mp mi).2;have := (mem_filter.mp mj).2;omega)


def pairLoad (I : Finset Pt) (B : Pt → Finset V) (x y : V) :=
  (I.filter fun i => x ∈ B i ∧ y ∈ B i).card

theorem linksBound {x y : V} (h : Pack S I B) (c : S.card=11) (ne : x≠y)
    (mx : x ∈ S) (my : y ∈ S) (sz : ∀ i ∈ I, 4 ≤ (B i).card) : pairLoad I B x y ≤ 4 := by
  let U := ({x,y} : Finset V)
  have hu : U.card=2 := by simp [U,ne]
  have us : U ⊆ S := by simp [U,insert_subset_iff,singleton_subset_iff,mx,my]
  let J := I.filter fun i => x ∈ B i ∧ y ∈ B i
  have p := Z.restrictPack h (show J ⊆ I from filter_subset _ _)
  have a := Z.tripleBudget p U 2 1 rfl
  have b := sum_le_sum (s:=J) (f:=fun _ => 2) (g:=fun i =>
    (B i ∩ U).card.choose 2 * (B i \ U).card.choose 1) (by
      intro i mi
      obtain ⟨ii,u,v⟩ := mem_filter.mp mi
      have e : U ⊆ B i := by simp [U,insert_subset_iff,singleton_subset_iff,u,v]
      rw [inter_eq_right.mpr e,card_sdiff_of_subset e,hu,Nat.choose_one_right,Nat.choose_self,one_mul]
      have := sz _ ii
      omega)
  rw [sum_const,smul_eq_mul] at b
  rw [card_sdiff_of_subset us,hu,c,Nat.choose_self,Nat.choose_one_right,one_mul] at a
  change J.card ≤ 4
  omega

theorem systemShape (h : Pack S I B) (c : S.card=11) (n : I.card=29)
    (sz : ∀ i ∈ I, 4 ≤ (B i).card ∧ (B i).card ≤ 5)
    (l : ∀ x ∈ S, 10 ≤ load I B x ∧ load I B x ≤ 12)
    (r : ∀ x ∈ S, load I B x=10 → ∀ y ∈ S, y ≠ x → 3 ≤ pairLoad I B x y) :
    LP30.Shape S (binsOf I B 5 ∪ binsOf I B 4) := by
  have ie : Set.InjOn B ↑I := by
    intro i mi j mj eq
    by_contra ne
    have t := h.meet i mi j mj ne
    rw [← eq,inter_self] at t
    have := (sz _ mi).1
    omega
  have eq : binsOf I B 5 ∪ binsOf I B 4 = I.image B := by
    apply Finset.Subset.antisymm (extracted h c).2.1
    intro u mu
    obtain ⟨i,mi,rfl⟩ := mem_image.mp mu
    have e := sz _ mi
    rcases (show (B i).card=5 ∨ (B i).card=4 by omega) with h|h
    · exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨mi,h⟩))
    exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mi,h⟩))
  rw [eq]
  have count (p : Finset V → Prop) [DecidablePred p] :
      ((I.image B).filter p).card = (I.filter fun j => p (B j)).card := by
    rw [filter_image,card_image_of_injOn (ie.mono (filter_subset _ _))]
  have deg (x) : LP30.degree (I.image B) x = load I B x := count (fun a => x ∈ a)
  refine ⟨?_,(card_image_of_injOn ie).trans n,?_,?_⟩
  · intro x mx y my ne
    obtain ⟨i,mi,rfl⟩ := mem_image.mp mx
    obtain ⟨j,mj,rfl⟩ := mem_image.mp my
    exact h.meet _ mi _ mj (fun e => ne (congrArg _ e))
  · intro x mx
    rw [deg]
    exact l _ mx
  intro x mx y my ne
  rw [deg,show LP30.links (I.image B) x y = pairLoad I B x y from count (fun a => x ∈ a ∧ y ∈ a)]
  refine ⟨linksBound h c ne mx my (fun i m => (sz i m).1),?_⟩
  have := l _ mx
  by_cases a : load I B x=10
  · have := r x mx a y my ne.symm;omega
  omega
end G30
