import Ten114
import Terms28
open Finset
namespace Best
open F5 (V Family Listed Present Bucket)
open Z (Pack load weight)
set_option maxHeartbeats 4600000
set_option maxRecDepth 30000

theorem filtered {n : ℕ} {X : Finset V} {f : Fin n → V} {s : Bucket}
    (hf : F5.Labels X f) (a : F5.FiniteList n s) (p : Finset V → Bool) :
    (((s.map (F5.rel f)).toFinset).filter fun u => p u=true).card =
      (s.filter (p ∘ F5.rel f)).length := by
  rw [← List.toFinset_filter,List.filter_map]
  apply F5.howMany hf
  simp only [F5.FiniteList,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at a ⊢
  exact ⟨a.1.filter _,fun i m => a.2 _ (List.mem_filter.mp m).1⟩
theorem getLabel {n : ℕ} {f : Fin n → V} (hf : Function.Injective f) (i : Fin n) (z : ℕ) :
    f i ∈ F5.rel f z ↔ z.testBit i.val = true := by
  simp [F5.rel,F5.decode,hf.eq_iff]
def deg (s : Bucket) (i : ℕ) := (s.filter fun x => x.testBit i).length
def twins (s : Bucket) (i j : ℕ) := (s.filter fun x => x.testBit i && x.testBit j).length
def ok10 (s : Bucket) :=
  F5.FiniteList 10 s && decide (s.length=27) &&
    ((List.range 10).any (fun i => decide (12≤deg s i)) ||
    (List.range 10).all fun i => (List.range 10).all fun j =>
      decide (i=j ∨ 10<deg s i ∨ 10<deg s j ∨ twins s i j≤2))
theorem all10 : ∀ s ∈ G28.ten, ok10 s=true := by
  have t : G28.ten.all ok10 := by decide +kernel
  exact List.all_eq_true.mp t

def Cover10 : Prop := ∀ (X I : Finset V) (B : V → Finset V), Pack X I B → X.card=10 →
  I.card=27 → weight I B=108 → Listed 10 X (I.image B) G28.ten
variable {X I : Finset V} {B : V → Finset V}
theorem pair27 (cert : Cover10) (h : Pack X I B) (hx : X.card=10) (hi : I.card=27)
    (full : ∀ i ∈ I, (B i).card=4) (cap : ∀ x ∈ X, load I B x≤11)
    {x y : V} (mx : x ∈ X) (my : y ∈ X) (ne : x≠y)
    (lx : load I B x≤10) (ly : load I B y≤10) :
    (I.filter fun i => x ∈ B i ∧ y ∈ B i).card≤2 := by
  have w : weight I B=108 := by
    unfold weight;rw [sum_congr rfl full,sum_const,smul_eq_mul,hi]
  obtain ⟨s,ms,f,hf,p⟩ := cert _ _ _ h hx hi w
  have test := all10 s ms
  simp only [ok10,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,List.all_eq_true,
    List.mem_range,Bool.or_eq_true] at test
  obtain ⟨⟨a,l⟩,u⟩ := test
  have inj : Set.InjOn B ↑I := by
    intro i m j n e
    by_contra ij
    have c := h.meet _ m _ n ij
    rw [← e,inter_self,full _ m] at c;omega
  have eq : (s.map (F5.rel f)).toFinset=I.image B := by
    apply eq_of_subset_of_card_le
    · intro t mt
      obtain ⟨z,mz,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mt)
      exact p z mz
    rw [F5.howMany hf a,l,card_image_of_injOn inj,hi]
  have sel (v : Finset V → Bool) :
      (I.filter fun j => v (B j)=true).card = (s.filter (v ∘ F5.rel f)).length := by
    have q := filtered hf a v
    rw [eq,filter_image,card_image_of_injOn (inj.mono (filter_subset _ _))] at q
    exact q
  have d (i : Fin 10) : load I B (f i)=deg s i.val := by
    have r := sel (fun a => decide (f i ∈ a))
    simpa [deg,load,Function.comp_def,getLabel hf.1] using r
  rcases u with ⟨i,ii,w⟩|u
  · have t := d ⟨i,ii⟩
    exact False.elim ((cap _ (hf.2 ⟨i,ii⟩)).not_gt (w.trans_eq t.symm))
  obtain ⟨i,_,rfl⟩ := mem_image.mp (show x ∈ univ.image f by rw [F5.whole hf hx];exact mx)
  obtain ⟨j,_,rfl⟩ := mem_image.mp (show y ∈ univ.image f by rw [F5.whole hf hx];exact my)
  have s0 := u i.val i.isLt j.val j.isLt
  have ij : i.val≠j.val := fun e => ne (congrArg f (Fin.ext e))
  rw [d i] at lx
  rw [d j] at ly
  have b : twins s i.val j.val ≤ 2 := by omega
  have r := sel (fun a => decide (f i ∈ a ∧ f j ∈ a))
  simp only [Function.comp_def,getLabel hf.1,decide_eq_true_eq, show ∀ a b : Bool, decide (a=true ∧ b=true) = (a && b) by decide] at r
  rw [r]
  exact b
#print axioms pair27
end Best
