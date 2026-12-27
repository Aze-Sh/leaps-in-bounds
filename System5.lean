import Extend5
open Finset Z R2
namespace F5
set_option maxHeartbeats 2000000
structure System (S : Finset V) (P Q : Family) (n : ℕ) : Prop where
  p : fixed n 5 S P
  q : fixed n 4 S Q
  cross : ∀ u ∈ Q, ∀ v ∈ P, (u ∩ v).card ≤ 2

variable {n : ℕ} {S : Finset V} {P Q : Family} {s : Bucket} {cat : Bins}
theorem finalStep (h : System S P Q n) (s0 : Present n S P s) {k : ℕ}
    (c : Q.card=k) {t : Search}
    (cert : searchOK n cat s (candidates n 4 s) k t) : Listed n S (P ∪ Q) cat := by
  obtain ⟨f,hf,a⟩ := s0
  exact searchSound hf t h.q.2.1 subset_union_right c (fun x mx => mem_union.mpr (Or.inl (a x mx)))
    (startRoom hf h.q h.cross a) cert

theorem noCover (h : System S P Q n) (s0 : Present n S P s)
    (cov : ∀ x ∈ S, ∃ u ∈ Q, x ∈ u) {j : ℕ} (hj : j < n)
    (miss : (candidates n 4 s).all (fun x => !(x.testBit j)) = true) : False := by
  obtain ⟨f,hf,a⟩ := s0
  obtain ⟨u,mu,m⟩ := cov _ (hf.2 ⟨j,hj⟩)
  obtain ⟨x,mx,eq⟩ := startRoom hf h.q h.cross a u mu
  rw [← eq] at m
  obtain ⟨y,my,e⟩ := mem_image.mp m
  subst_vars
  have ey : y=⟨j,hj⟩ := hf.1 e
  have b := (mem_filter.mp my).2
  rw [ey] at b
  have z := List.all_eq_true.mp miss x mx
  simp [b] at z

theorem star12 (h : fixed 12 5 S P) (c : P.card=12) :
    ∃ T ⊆ P, AllOf true 12 S T := by
  have big : ∃ x ∈ S, 5 ≤ (P.filter (fun u => x ∈ u)).card := by
    by_contra! bad
    have a := sum_le_card_nsmul S (load P id) 4 (fun x mx => Nat.le_of_lt_succ (bad _ mx))
    have b (u) (mu : u ∈ P) : (id u).card=5 := (h.2.2 _ mu).2
    rw [smul_eq_mul,h.1,loadTotal (B:=id) (fun i mi => (h.2.2 i mi).1),weight,sum_congr rfl b,
        sum_const,smul_eq_mul,c] at a
    omega
  obtain ⟨x,mx,g⟩ := big
  exact ⟨_,filter_subset _ _,⟨h.1,fun u m v z => h.2.1 u (mem_filter.mp m).1 v (mem_filter.mp z).1,
    fun i mi => h.2.2 i (mem_filter.mp mi).1⟩,g,fun _ => ⟨x,mx,fun _ m => (mem_filter.mp m).2⟩⟩

theorem presentMono {U : Family} (h : Present n S U s) (sub : U ⊆ P) : Present n S P s := by
  obtain ⟨f,hf,p⟩ := h
  exact ⟨f,hf,fun x mx => sub (p x mx)⟩
theorem listedMono {U : Family} (h : Listed n S U cat) (sub : U ⊆ P) : Listed n S P cat := by
  obtain ⟨t,m,g⟩ := h
  exact ⟨t,m,presentMono g sub⟩

def binsOf (I : Finset V) (B : V → Finset V) (k : ℕ) := (I.filter (fun i => (B i).card=k)).image B
variable {I : Finset V} {B : V → Finset V}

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

end F5
