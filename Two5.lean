import Fee5
open Finset Z R2
namespace F5
abbrev Eleven := Full 29 11 117 23 noSix
abbrev Twelve := Local 29 12 124 13 24 anyLine

theorem bound12 (c : Twelve) {A : M} (f : Free A) (mass : total A=331)
    {i : V} (l : d A i ≤ 13) {S} (sub : S ⊆ row A i) (size : S.card=12) :
    occ A i S < 124 := by
  have g := bound9 f (by decide) (by decide) (by rw [mass];decide)
  have bd := (tw (rowBound A f i S sub) size (by simp) (by simp)).1
  rw [← occWeight,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin] at bd
  have s := splitMass A i S
  by_contra! bad
  have t := c A f g i trivial _ sub size l (by omega)
  omega

theorem new29 (e : Eleven) (c : Twelve) : Frozen29.Target := by
  apply finish29
  intro A f mass i de du eq
  have p := bound9 f (by decide) (by decide) (by rw [mass];decide)
  unfold bill money R2.b at eq
  interval_cases k : d A i
  · left;exact ⟨k,by omega⟩
  · right; refine ⟨rfl,?_⟩
    by_contra! no
    exact reject i f p e no k (by omega) (by rw [mass])
  · have u := bound12 c f mass (i:=i) (by omega) (Subset.refl _) k
    rw [occCost] at u; omega
  · have v : occ A i (row A i) = 133 := by rw [occCost];omega
    exfalso
    apply denseDone (n:=29) (v:=133) (Or.inl rfl) rfl A i _ f (Subset.refl _) k v
    intro x mx
    have a := bound12 c f mass (i:=i) (by omega) (erase_subset x (row A i))
      (by rw [card_erase_of_mem mx,show (row A i).card=13 from k])
    unfold occ at a v
    rw [← add_sum_erase _ _ mx] at v
    omega
end F5
