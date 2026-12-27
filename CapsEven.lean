import TenEven
import Project28
open Finset Z R2
namespace G28
abbrev V := Fin 29
set_option maxHeartbeats 2600000
variable {X I : Finset V} {B : V → Finset V}
theorem full12 (h : Pack X I B) (hx : X.card=12) (hi : I.card=27)
    (w : weight I B=120) :
    (I.filter fun i => (B i).card=5).card=12 ∧
    (I.filter fun i => (B i).card=4).card=15 ∧ (∀ i ∈ I, 4 ≤ (B i).card) := by
  have sm := noSix120 h hx hi w.ge
  have bot := (small5 h hx.le sm).2 (by omega)
  have a := sum_congr (s₁:=I) rfl (f:=fun j => (B j).card)
    (g:=fun j => 4+if (B j).card=5 then 1 else 0) (by
      intro j mj;have := sm _ mj;have := bot _ mj;split <;> omega)
  have e := sum_congr (s₁:=I) rfl (f:=fun j => (B j).card+(if (B j).card=4 then 1 else 0))
    (g:=fun _ => 5) (by
      intro j mj;have := sm _ mj;have := bot _ mj;split <;> omega)
  rw [sum_add_distrib,sum_const,smul_eq_mul,← card_filter,hi] at a e
  refine ⟨?_,?_,bot⟩ <;> unfold weight at w <;> omega

theorem bound13 (h : Pack X I B) (hx : X.card=13) (hi : I.card=27) :
    weight I B ≤ 128 := by
  by_contra! w
  obtain ⟨x,mx,l⟩ := exists_min_image X (load I B) (card_pos.mp (by omega))
  have t := Z.thirt h hx (by omega) (by omega)
  have u := sum_le_sum l
  rw [sum_const,smul_eq_mul,hx,Z.loadTotal h.sub] at u
  let J := I.filter fun i => x ∈ B i
  let A i := (B i).erase x
  have c : load I B x=J.card := rfl
  have e : weight I A + J.card = weight I B := Z.weightErase x I B
  have hj : Pack (X.erase x) I A := Z.packDelete h x
  have yc : (X.erase x).card=12 := by rw [card_erase_of_mem mx,hx]
  have lin : Sharp.Linear J A := by
    intro i mi j mj ne
    have p := h.meet i (mem_filter.mp mi).1 j (mem_filter.mp mj).1 ne
    rw [show A i ∩ A j = (B i ∩ B j).erase x by ext; simp [A];tauto,
       card_erase_of_mem (mem_inter.mpr ⟨(mem_filter.mp mi).2,(mem_filter.mp mj).2⟩)]
    omega
  have cap := (tw hj yc (by omega) (by omega)).1
  obtain ⟨q,_,sm⟩ := full12 hj yc hi (by omega)
  obtain ⟨L,ls,lc⟩ := exists_subset_card_eq (show 8 ≤ J.card by omega)
  have li : L ⊆ I := ls.trans (filter_subset _ _)
  have lt : Sharp.Linear L A := fun _ i _ j => lin _ (ls i) _ (ls j)
  have a := Sharp.linearFour hj yc li lc (fun _ m => sm _ (li m)) lt
  have f := Sharp.eightAny hj yc (by omega) li lc a lt
  rw [q] at f
  omega

def back (x : V) : Pt := ⟨x.val%28,by omega⟩
theorem backEq (x : Pt) : back x.castSucc=x := by ext; simp [back,Nat.mod_eq_of_lt x.isLt]
theorem fixedSet {Y : Finset V} {J : Finset Pt} {R : Pt → Finset V}
    (h : Pack Y J R) (c : J.card=27) :
    ∃ (I : Finset V) (B : V → Finset V), Pack Y I B ∧ I.card=27 ∧ weight I B=weight J R ∧
      I.image B=J.image R ∧ ∀ x, load I B x=load J R x := by
  let I := J.image Fin.castSucc
  let B := fun i => R (back i)
  have inj : Function.Injective (fun x : Pt => x.castSucc) := Fin.castSucc_injective _
  have eq (i : Pt) : B i.castSucc=R i := by simp [B,backEq]
  refine ⟨I,B,⟨?_,?_⟩,(card_image_of_injective _ inj).trans c,?_,?_,?_⟩
  · intro i mi
    obtain ⟨j,m,rfl⟩ := mem_image.mp mi
    rw [eq]; exact h.sub _ m
  · intro i mi j mj ne
    obtain ⟨r,m,rfl⟩ := mem_image.mp mi
    obtain ⟨s,l,rfl⟩ := mem_image.mp mj
    rw [eq,eq]
    exact h.meet r m s l (fun e => ne (congrArg Fin.castSucc e))
  · unfold weight I
    rw [sum_image inj.injOn]
    simp_rw [eq]
  · unfold I
    rw [image_image]
    congr 1
    exact funext eq
  intro x
  unfold load I
  rw [card_filter,card_filter,sum_image inj.injOn]
  simp_rw [eq]
#print axioms bound13
#print axioms fixedSet
end G28
