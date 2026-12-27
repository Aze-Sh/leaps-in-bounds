import Shapes
import Out30
open Finset Z R2
namespace G30
open F5 (Bucket Bins)
set_option maxHeartbeats 2000000

theorem chooseTag {S : Finset Pt} (h : S.card ≤ 29) : ∃ g : Pt → F5.V, Set.InjOn g ↑S := by
  let e := Fintype.equivFinOfCardEq (show Fintype.card S=S.card by simp)
  let g (x : Pt) : F5.V := if m : x ∈ S then Fin.castLE h (e ⟨x,m⟩) else 0
  refine ⟨g,?_⟩
  intro x mx y my eq
  simp only [g,dif_pos (show x ∈ S from mx),dif_pos (show y ∈ S from my)] at eq
  have v : e ⟨x,mx⟩ = e ⟨y,my⟩ := Fin.ext (congrArg (@Fin.val 29) eq)
  exact congrArg Subtype.val (e.injective v)

variable {A : Mat30} {i : Pt} {S : Finset Pt} {g : Pt → F5.V}
def proj (A : Mat30) (S : Finset Pt) (g : Pt → F5.V) (j : Pt) :=
  (S ∩ row A j).image g

theorem projPack (f : Free A) (sub : S ⊆ row A i) (inj : Set.InjOn g ↑S) :
    Pack (S.image g) (univ.erase i) (proj A S g) := by
  have p := rowBound A f i S sub
  refine ⟨fun j mj => image_mono _ (p.sub j mj),?_⟩
  intro x mx y my ne
  unfold proj
  rw [← image_inter_of_injOn _ _ (inj.mono (Set.union_subset
    (show (↑(S ∩ row A x) : Set Pt) ⊆ ↑S from inter_subset_left) inter_subset_left))]
  exact card_image_le.trans (p.meet x mx y my ne)

theorem projWeight (A : Mat30) (i : Pt) (inj : Set.InjOn g ↑S) :
    weight (univ.erase i) (proj A S g)=occ A i S := by
  rw [occWeight]
  exact sum_congr rfl fun x _ => card_image_of_injOn (inj.mono inter_subset_left)

theorem colHit (A : Mat30) (inj : Set.InjOn g ↑S) {j : Pt} (m : j ∈ S) (y : Pt) :
    g j ∈ proj A S g y ↔ y ∈ row (tr A) j := by
  have e : y ∈ row (tr A) j ↔ j ∈ row A y := by simp [row,tr]
  rw [e]
  constructor
  · intro a
    obtain ⟨u,mu,v⟩ := mem_image.mp a
    rw [← inj (mem_inter.mp mu).1 m v]
    exact (mem_inter.mp mu).2
  intro t
  exact mem_image_of_mem _ (mem_inter.mpr ⟨m,t⟩)

theorem colLoad (sub : S ⊆ row A i) (inj : Set.InjOn g ↑S) {j : Pt} (m : j ∈ S) :
    load (univ.erase i) (proj A S g) (g j)+1=d (tr A) j := by
  have eq : (univ.erase i).filter (fun y => g j ∈ proj A S g y) = (row (tr A) j).erase i := by
    ext y
    simp only [mem_filter,mem_erase,mem_univ,and_true,colHit A inj m]
  rw [load,eq]
  exact card_erase_add_one (by simpa [row,tr] using sub m)

theorem colPair (sub : S ⊆ row A i) (inj : Set.InjOn g ↑S) {j r : Pt} (m : j ∈ S) (u : r ∈ S) :
    pairLoad (univ.erase i) (proj A S g) (g j) (g r)+1 =
      (row (tr A) r ∩ row (tr A) j).card := by
  have eq : (univ.erase i).filter (fun y => g j ∈ proj A S g y ∧ g r ∈ proj A S g y) =
      (row (tr A) r ∩ row (tr A) j).erase i := by
    ext y
    simp only [mem_filter,mem_erase,mem_univ,and_true,mem_inter,colHit A inj m,colHit A inj u]
    tauto
  rw [pairLoad,eq]
  exact card_erase_add_one (mem_inter.mpr ⟨by simpa [row,tr] using sub u, by simpa [row,tr] using sub m⟩)
end G30
