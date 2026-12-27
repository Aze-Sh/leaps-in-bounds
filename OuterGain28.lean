import ClassBill28
open Finset
open F5 (Bucket Bins conflicts has3)
open Quick (pack unit base b)
namespace Mark28
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
variable {n m r p k j : ℕ} {D : Bucket}

def Third (J : Finset Even.V) (g : Even.V→ℕ) :=
  ∀ u∈J, ∀ v∈J, ∀ w∈J,u≠v → u≠w → v≠w → has3 (g u &&& g v &&& g w)=false

variable {J : Finset Even.V} {g : Even.V → ℕ} {x y t e a s : ℕ}

theorem spotKept (h : Spot n p a y) (u : witness n p) (d : Even.Small D)
    (v : x<b) (c : conflicts D x y=false) :
    Spot n p (a ||| I11.active D n p x) y := by
  obtain ⟨i,hi,rfl,e⟩ := h
  refine ⟨i,hi,rfl,?_⟩
  rw [Nat.testBit_or,e,written u d v hi c];rfl

theorem spotOmit (h : Spot n p a y) (v : y≠I11.pix p j) :
    Spot n p (cutout a j) y := by
  obtain ⟨i,hi,rfl,e⟩ := h
  have z : 29*j≠29*i := by
    intro l;exact v (congrArg (I11.pix p) (show i=j by omega))
  exact ⟨i,hi,rfl,by simp [cutout,Nat.testBit_or,e,Nat.one_shiftLeft,Nat.testBit_two_pow,z]⟩

theorem paidAfter {i} (hi : i∈J) (k : ℕ) :
    pay k (J.erase i) g + (stable (g i)-k) = pay k J g := by
  rw [stablePop]
  exact sum_erase_add J (fun j => F5.pop (g j) 28-k) hi

theorem improves (d : separate D J g) (q : Third J g) {i} (hi : i∈J) :
    separate (g i::D) (J.erase i) g := by
  intro x mx y my ne
  obtain ⟨fx,l⟩ := mem_erase.mp mx
  obtain ⟨fy,r⟩ := mem_erase.mp my
  have h := d x l y r ne
  have t := q x l y r i hi ne fx fy
  rw [conflicts] at h ⊢
  rw [List.any_cons,t,h];rfl

theorem verified {P : Instance} {r d w a c : ℕ}
    (u : witness n P.high) (v : witness m P.both)
    (ok : search P n m d D a c e r w)
    (small : Even.Small D) (adj : separate D J g) (trip : Third J g)
    (hi : ∀ i∈J,12≤F5.pop (g i) 28 → Spot n P.high a (g i))
    (both : P.extra=true → ∀i∈J,Spot m P.both c (g i))
    (goal : e≤pay 11 J g) (target : r≤pay 10 J g) : False := by
  induction d generalizing D a c e r w J with
  | zero => simp [search] at ok
  | succ d ih =>
    rw [search] at ok
    split_ifs at ok
    · let L := J.filter (fun i => 12≤F5.pop (g i) 28)
      have part : pay 11 L g=pay 11 J g := by
        unfold pay L
        rw [sum_filter]
        apply sum_congr rfl
        intro i _
        split <;> omega
      have bound : pay 11 L g<e :=
        limit small ok (fun i mi j mj => adj i (mem_filter.mp mi).1 j (mem_filter.mp mj).1)
          (fun i mi => hi i (mem_filter.mp mi).1 (mem_filter.mp mi).2)
      exact bound.not_ge (part.symm ▸ goal)
    · rw [Bool.and_eq_true] at ok
      exact (limit small ok.2 adj (both ok.1)).not_ge target
    rw [Bool.and_eq_true] at ok
    let j := (w &&& 4095)-2
    let z := I11.pix P.high j
    by_cases present : ∃ i∈J,g i=z
    · obtain ⟨i,mi,mz⟩ := present
      have sz : z<b := pixSmall _ _
      apply ih ok.1 _ _ (J:=J.erase i) _ _ _ _ _
      · intro i' mm
        rcases List.mem_cons.mp mm with rfl|q
        · exact sz
        exact small _ q
      · have h := improves adj trip mi
        rw [mz] at h
        exact h
      · exact fun s ms t mt l ml => trip s (mem_erase.mp ms).2 t (mem_erase.mp mt).2 l (mem_erase.mp ml).2
      · intro r mr big
        obtain ⟨a,h⟩ := mem_erase.mp mr
        have y := adj i mi r h a.symm
        rw [mz] at y
        exact spotKept (hi r h big) u small sz y
      · intro fl r mr
        obtain ⟨a,h⟩ := mem_erase.mp mr
        have y := adj i mi r h a.symm
        rw [mz] at y
        exact spotKept (both fl r h) v small sz y
      · have e0 := paidAfter (g:=g) mi 11
        rw [mz] at e0
        change e-(stable z-11)≤pay 11 (J.erase i) g
        omega
      · have e0 := paidAfter (g:=g) mi 10
        rw [mz] at e0
        change r-(stable z-10)≤pay 10 (J.erase i) g
        omega
    apply ih ok.2 small adj trip _ both goal target
    intro i mi big
    exact spotOmit (hi i mi big) (fun q => present ⟨i,mi,q⟩)

#print axioms verified
end Mark28
