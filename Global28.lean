import CapsEven
import Out28
open Finset Z R2
namespace G28
set_option maxHeartbeats 2100000
open F5 (Bins Listed)
def Chart (n w : ℕ) (cat : Bins) : Prop :=
  ∀ (X I : Finset V) (B : V → Finset V), Pack X I B → X.card=n → I.card=27 →
    weight I B=w → (n=11 → ∀ x ∈ X, 7 ≤ load I B x) → Listed n X (I.image B) cat
def Clears (n w t : ℕ) : Prop :=
  ∃ cat, Chart n w cat ∧ ∀ s ∈ cat, Avoid n t s
def Ready : Prop := Clears 10 108 13 ∧ Clears 11 113 17 ∧ Clears 12 120 19
variable {A : Mat28} {i : Pt}

theorem tag (A : Mat28) (f : Free A) (i : Pt) :
    ∃ (X I : Finset V) (B : V → Finset V), Pack X I B ∧ X.card=d A i ∧ I.card=27 ∧
      weight I B=cost A i ∧ X=(row A i).image Fin.castSucc ∧
      I.image B=project A i (row A i) Fin.castSucc ∧
      ∀ y ∈ row A i, load I B y.castSucc+1=d (tr A) y := by
  let S := row A i
  let g := fun x : Pt => x.castSucc
  have inj : Function.Injective g := Fin.castSucc_injective _
  let J := univ.erase i
  let R j := (S ∩ row A j).image g
  have p := packRow A f i
  have h : Pack (S.image g) J R := by
    refine ⟨fun j mj => image_subset_image (p.sub _ mj),?_⟩
    intro j mj k mk ne
    unfold R
    rw [← image_inter _ _ inj,card_image_of_injective _ inj]
    exact p.meet _ mj _ mk ne
  obtain ⟨I,B,hb,hi,t,u,l⟩ := fixedSet h (by simp [J])
  refine ⟨_,I,B,hb,card_image_of_injective _ inj,hi,?_,rfl,u,?_⟩
  · rw [t]
    exact sum_congr rfl (fun _ _ => card_image_of_injective _ inj)
  intro y my
  rw [l]
  have e : J.filter (y.castSucc ∈ R ·) = (row (tr A) y).erase i := by
    ext j
    have inc : y.castSucc ∈ R j ↔ y ∈ row A j := by
      change g y ∈ (S ∩ row A j).image g ↔ _
      constructor
      · intro s
        obtain ⟨z,mz,hz⟩ := mem_image.mp s
        exact inj hz ▸ (mem_inter.mp mz).2
      exact fun t => mem_image_of_mem g (mem_inter.mpr ⟨my,t⟩)
    simp only [J,mem_erase,mem_filter,mem_univ,true_and,inc]
    simp [row,tr]
  rw [load,e]
  exact card_erase_add_one (show i ∈ row (tr A) y by simpa [row,tr] using my)

theorem cut {n w t} (r : Clears n w t) (short : n+w+10*(28-n)+t < 312)
    (f : Free A) (m : total A=312) (k : d A i=n)
    (l : n=11 → ∀ x ∈ row A i, 8 ≤ d (tr A) x) : cost A i≠w := by
  intro z
  obtain ⟨cat,c,all⟩ := r
  obtain ⟨X,I,B,h,sz,hi,t0,e,u,g⟩ := tag A f i
  have low (e11 : n=11) (x) (mx : x ∈ X) : 7 ≤ load I B x := by
    rw [e] at mx
    obtain ⟨j,mj,rfl⟩ := mem_image.mp mx
    have q := l e11 j mj
    have := g j mj
    omega
  obtain ⟨s,ms,p⟩ := c _ _ _ h (sz.trans k) hi (t0.trans z) low
  rw [e,u] at p
  have a := all s ms A f i k Fin.castSucc (Fin.castSucc_injective _).injOn p
  have v := splitMass A i (row A i)
  rw [m,k,occCost,z,show (row A i).card=n from k] at v
  omega
def due (A : Mat28) (i : Pt) := if d A i ≤ 7 then d A i else 0
def gain (A : Mat28) (i : Pt) := ∑ x ∈ row A i, if d (tr A) x ≤ 7 then 1 else 0

theorem exchange (A : Mat28) : ∑ i, gain A i = ∑ x, due (tr A) x := by
  unfold gain row
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_filter,sum_const,smul_eq_mul]
  change d (tr A) x * _ = _
  unfold due
  split <;> simp_all

theorem line (cert : Ready) (f : Free A) (m : total A=312) (i : Pt) :
    cost A i+15*d A i + due A i ≤ d A i*(d A i-1)+167+gain A i := by
  have h := packRow A f i
  have ic : (univ.erase i).card=27 := by simp
  unfold due
  by_cases lo : d A i ≤ 9
  · have v := smallK h lo
    rw [ic] at v
    change 3*cost A i ≤ (d A i).choose 3 + 27*8 at v
    generalize d A i=k at lo v ⊢
    interval_cases k <;> norm_num [Nat.choose] at v ⊢ <;> omega
  rw [if_neg (show ¬d A i≤7 by omega),add_zero]
  have gu := nonneg A (by decide) (by decide) f i
  unfold bill money R2.b at gu
  by_cases k : d A i=10
  · have t := cut cert.1 (by decide) f m k (by intro no;omega)
    rw [k] at gu ⊢
    omega
  by_cases a : d A i=11
  · rw [a] at gu ⊢
    by_cases low : ∃ x ∈ row A i,d (tr A) x≤7
    · obtain ⟨x,mx,dx⟩ := low
      have v : 1 ≤ gain A i := by
        unfold gain
        rw [← card_filter]
        exact card_pos.mpr ⟨x,mem_filter.mpr ⟨mx,dx⟩⟩
      omega
    push Not at low
    have v := cut cert.2.1 (by decide) f m a (fun _ => low)
    omega
  by_cases z : d A i=12
  · have v := cut cert.2.2 (by decide) f m z (by intro no;omega)
    rw [z] at gu ⊢
    omega
  by_cases j : d A i=13
  · obtain ⟨X,I,B,hb,sz,hi,t,_⟩ := tag A f i
    have v := bound13 hb (sz.trans j) hi
    rw [j];omega
  have v : 14 ≤ d A i := by omega
  have bound := grow h (u:=129) (show 13 ≤ d A i by omega)
    (fun _ _ hh xl => by have a := thirt hh xl (by omega) (by omega);omega)
  change cost A i ≤ 129+(d A i-13)*(129/13) at bound
  have lm : d A i≤28 := (card_le_univ _).trans (by simp)
  generalize d A i=j at v lm bound ⊢
  interval_cases j <;> norm_num at bound ⊢ <;> omega

theorem side (cert : Ready) (f : Free A) (m : total A=312) :
    (∑ i,cost A i)+15*312+(∑ i,due A i) ≤
    (∑ j,cost (tr A) j)+28*167+(∑ j,due (tr A) j) := by
  have t := sum_le_sum (s:=univ) (fun i _ => line cert f m i)
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,exchange] at t
  rw [costSum (tr A),← m]
  exact t
theorem finish (c : Ready) : ¬ ZGoal 28 3 312 := by
  intro ex
  obtain ⟨A,f,m⟩ := exactWeight 28 312 ex
  have s := side c f m
  have t := side c (trFree f) ((trTotal A).trans m)
  rw [show tr (tr A)=A from rfl] at t
  omega
#print axioms finish
end G28
