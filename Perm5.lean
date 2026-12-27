import Outside5
open Finset Z R2
namespace F5
def apart (F : Family) := ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 2
def fixed (n k : ℕ) (S : Finset V) (F : Family) :=
  S.card=n ∧ apart F ∧ ∀ x ∈ F, x ⊆ S ∧ x.card=k
def poolN (n k : ℕ) := (List.range (2^n)).filter fun v => pop v n == k
def pass (n x y : ℕ) := decide (pop (x &&& y) n ≤ 2)
def candidates (n k : ℕ) (s : Bucket) := (poolN n k).filter fun x => s.all (pass n x)
def already {n : ℕ} (f : Fin n → V) (P : Family) (s : Bucket) := ∀ x ∈ s, rel f x ∈ P
def room {n : ℕ} (f : Fin n → V) (Q : Family) (s : Bucket) :=
  ∀ u ∈ Q, ∃ x ∈ s, rel f x=u
def Listed (n : ℕ) (S : Finset V) (F : Family) (catalog : Bins) :=
  ∃ t ∈ catalog, Present n S F t

variable {n k : ℕ} {S : Finset V} {f : Fin n → V} {P Q : Family}
theorem decSize (n x : ℕ) : (decode n x).card=pop x n := by
  rw [decode,card_filter,countEq,Finset.sum_range]

theorem passOk (h : Function.Injective f) (x y : ℕ) :
    pass n x y = true ↔ (rel f x ∩ rel f y).card ≤ 2 := by
  have eq : decode n x ∩ decode n y = decode n (x &&& y) := by
    ext j; simp [decode,Nat.testBit_and]
  rw [rel,rel,← image_inter _ _ h,card_image_of_injective _ h,eq,decSize,pass,decide_eq_true_eq]

theorem whole (hf : Labels S f) (cs : S.card = n) : univ.image f = S :=
  eq_of_subset_of_card_le (image_subset_iff.mpr (fun i _ => hf.2 i))
    (by rw [card_image_of_injective _ hf.1,card_univ,Fintype.card_fin,cs])

theorem mkLabel (hf : Labels S f) (cs : S.card=n) {u : Finset V} (sub : u ⊆ S) (size : u.card=k) :
    ∃ x ∈ poolN n k, rel f x = u := by
  obtain ⟨x,b,p⟩ := packBits n (fun j => if h : j < n then decide (f ⟨j,h⟩ ∈ u) else false)
  have e (j : Fin n) : j ∈ decode n x ↔ f j ∈ u := by
    simp [decode,p _ j.isLt]
  have d : rel f x = u := by
    ext y
    constructor
    · intro m
      obtain ⟨j,h,rfl⟩ := mem_image.mp m
      exact (e j).mp h
    · intro m
      obtain ⟨j,_,rfl⟩ := mem_image.mp (show y ∈ univ.image f from (whole hf cs).symm ▸ sub m)
      exact mem_image_of_mem f ((e j).mpr m)
  have sz := congrArg Finset.card d
  rw [rel,card_image_of_injective _ hf.1,decSize,size] at sz
  exact ⟨x,by simp [poolN,b,sz],d⟩

theorem startRoom {s : Bucket} (hf : Labels S f) (g : fixed n k S Q)
    (cross : ∀ u ∈ Q, ∀ v ∈ P, (u ∩ v).card ≤ 2) (v : already f P s) :
    room f Q (candidates n k s) := by
  intro u hu
  obtain ⟨x,mx,e⟩ := mkLabel hf g.1 (g.2.2 _ hu).1 (g.2.2 _ hu).2
  exact ⟨x,List.mem_filter.mpr ⟨mx,List.all_eq_true.mpr fun y my =>
    (passOk hf.1 x y).mpr (by rw [e];exact cross _ hu _ (v _ my))⟩,e⟩

def rho (n p : ℕ) (i : Fin n) : Fin n := ⟨((p >>> (4*i.val)) &&& 15) % n,
  Nat.mod_lt _ (by have := i.isLt;omega)⟩
def goodPerm (n p q : ℕ) := (List.finRange n).all fun i => rho n q (rho n p i) == i
def moved (n p y x : ℕ) := (List.finRange n).all fun i =>
  y.testBit i.val == x.testBit (rho n p i).val
abbrev Link := ℕ × ℕ × ℕ
def checkMove (n : ℕ) (s : Bucket) (cat : Bins) (w : Link) :=
  let p := w.1
  let q := w.2.1
  let j := w.2.2
  goodPerm n p q && (cat[j]?).any (fun (t : Bucket) => t.all (fun y => s.any (moved n p y)))
theorem permOk {p q : ℕ} (v : goodPerm n p q) : Function.Injective (rho n p) :=
  Function.LeftInverse.injective (g:=rho n q) (fun i =>
    beq_iff_eq.mp (List.all_eq_true.mp v i (List.mem_finRange i)))

theorem moveSet {p y x : ℕ} (inj : Function.Injective (rho n p)) (v : moved n p y x) :
    (decode n y).image (rho n p)=decode n x := by
  have onto := Finite.surjective_of_injective inj
  ext j
  obtain ⟨i,rfl⟩ := onto j
  have e : rho n p i ∈ (decode n y).image (rho n p) ↔ i ∈ decode n y := by
    simp [mem_image,inj.eq_iff]
  rw [e]
  have z := beq_iff_eq.mp (List.all_eq_true.mp v i (List.mem_finRange i))
  simp [decode,z]

theorem moveOk (hf : Labels S f) {s : Bucket} {cat : Bins} {w : Link}
    (v : already f P s) (c : checkMove n s cat w) : Listed n S P cat := by
  obtain ⟨p,q,j⟩ := w
  simp only [checkMove,Bool.and_eq_true] at c
  have r := permOk c.1
  cases e : cat[j]? with
  | none => simp [e] at c
  | some t =>
    refine ⟨t,List.mem_of_getElem? e, f ∘ rho n p,⟨hf.1.comp r,fun i => hf.2 _⟩,?_⟩
    intro y my
    have chk : t.all (fun a => s.any (moved n p a)) = true := by simpa [e] using c.2
    obtain ⟨x,mx,hx⟩ := List.any_eq_true.mp (List.all_eq_true.mp chk y my)
    rw [rel,← image_image,moveSet r hx]
    exact v x mx
end F5
