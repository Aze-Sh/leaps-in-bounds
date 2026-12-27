import HighPairs
open Finset
open Z (Pack load weight sumLoads restrictPack tw)
namespace Best
open F5 (V Family)
set_option maxHeartbeats 1800000

def incid (F : Family) (x : V) := (F.filter (fun u => x ∈ u)).card
def fine (F : Family) (u : Finset V) := 6-u.card-(u.filter fun x => incid F x=10).card
structure Hard (X : Finset V) (F : Family) : Prop where
  size : F.card=29
  lower : ∀ x ∈ X, 10 ≤ incid F x
  upper : ∀ x ∈ X, incid F x ≤ 11
  pair : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → (F.filter (fun u => x ∈ u ∧ y ∈ u)).card ≤ 4
  score : 12 ≤ ∑ u ∈ F, fine F u

variable {ι : Type} [DecidableEq ι] {X : Finset V} {I : Finset ι} {B : ι → Finset V}
theorem inject126 (h : Pack X I B) (hx : X.card=12) (hi : I.card=29) (w : weight I B=126) :
    Set.InjOn B I := by
  intro i mi j mj eq
  by_contra ne
  have cap := h.meet i mi j mj ne
  rw [eq,inter_self] at cap
  have m : j ∈ I.erase i := mem_erase.mpr ⟨Ne.symm ne,mj⟩
  have c : ((I.erase i).erase j).card=27 := by rw [card_erase_of_mem m,card_erase_of_mem mi,hi]
  have t := (tw (restrictPack h ((erase_subset j (I.erase i)).trans (erase_subset i I))) hx
    (by omega) (by omega)).1
  have e : weight ((I.erase i).erase j) B+(B j).card+(B i).card=weight I B := by
    unfold weight
    rw [sum_erase_add _ _ m,sum_erase_add _ _ mi]
  rw [eq] at e
  omega

theorem countImage (inj : Set.InjOn B I) (x) :
    incid (I.image B) x = load I B x := by
  unfold incid load
  rw [filter_image,card_image_of_injOn (inj.mono (filter_subset _ _))]

theorem pairImage (inj : Set.InjOn B I) (x y) :
    ((I.image B).filter (fun u => x ∈ u ∧ y ∈ u)).card =
      (I.filter (fun i => x ∈ B i ∧ y ∈ B i)).card := by
  rw [filter_image,card_image_of_injOn (inj.mono (filter_subset _ _))]

theorem scoreImage (h : Pack X I B) (inj : Set.InjOn B I) (L : Finset ι) (sub : L ⊆ I)
    (c : L.card=12) (p : X.card=12) (q : (X.filter (fun x => load I B x=10)).card=6)
    (loads : ∀ x ∈ X, load L B x = if load I B x=10 then 2 else 6) :
    12 ≤ ∑ u ∈ I.image B, fine (I.image B) u := by
  let E := X.filter (fun x => load I B x=10)
  have v : ∑ i ∈ L, (B i).card = 48 := by
    have a := sum_congr (s₁:=X) (f:=fun x => load L B x+4*(if load I B x=10 then 1 else 0))
      (g:=fun _ => 6) rfl (by intro x mx;rw [loads x mx];split <;> decide)
    rw [sum_add_distrib,← mul_sum,← card_filter,q,sum_const,smul_eq_mul,p,sumLoads] at a
    have t := sum_congr (s₁:=L) (f:=fun i => (X ∩ B i).card) (g:=fun i => (B i).card)
      rfl (fun i mi => by rw [inter_eq_right.mpr (h.sub _ (sub mi))])
    rw [t] at a
    omega
  have r : ∑ i ∈ L, ((B i).filter (fun x => incid (I.image B) x=10)).card=12 := by
    have a : ∑ x ∈ E, load L B x = 12 := by
      rw [sum_congr (g:=fun _ => 2) rfl (by
        intro x mx;rw [loads x (mem_filter.mp mx).1,if_pos (mem_filter.mp mx).2]),
        sum_const,smul_eq_mul,show E.card=6 from q]
    rw [sumLoads] at a
    refine Eq.trans (sum_congr rfl ?_) a
    intro i mi
    congr 1
    ext x
    simp only [mem_filter,mem_inter,E,countImage inj]
    have b := h.sub i (sub mi)
    exact ⟨fun u => ⟨⟨b u.1,u.2⟩,u.1⟩,fun u => ⟨u.2,u.1.2⟩⟩
  rw [sum_image inj]
  refine le_trans ?_ (sum_le_sum_of_subset sub)
  have u := sum_le_sum (s:=L) (f:=fun _ => 6)
    (g:=fun i => fine (I.image B) (B i)+(B i).card+((B i).filter (fun x => incid (I.image B) x=10)).card)
    (by intro i _;unfold fine;omega)
  rw [sum_add_distrib,sum_add_distrib,v,r,sum_const,smul_eq_mul,c] at u
  omega
#print axioms scoreImage
end Best
