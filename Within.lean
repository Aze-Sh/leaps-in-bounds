import FirstFour
import Dual
open Finset F5
namespace LP30
variable {S : Finset V} {P Q : Family}
theorem route (sys : System S P Q 11) (p : P.card=4) (q : Q.card=25)
    (shape : Shape S (P ∪ Q)) {s : Bucket}
    (rep : Present 11 S P s) (distinct : FiniteList 11 s) (len : s.length=4)
    {T : Cert} (t : check s (candidates 11 4 s) 25 T) : Listed 11 S (P ∪ Q) cat := by
  obtain ⟨f,hf,u⟩ := rep
  have eq : (s.map (rel f)).toFinset=P := by
    apply eq_of_subset_of_card_le
    · intro b mb
      obtain ⟨x,mx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mb)
      exact u _ mx
    rw [howMany hf distinct,p,len]
  have ds : Disjoint P Q := by
    apply disjoint_left.mpr
    intro v a b
    have := (sys.p.2.2 _ a).2
    have := (sys.q.2.2 _ b).2
    omega
  have acc : Accounts f (P ∪ Q) Q s := by
    intro c
    rw [sum_union ds,← eq]
    simp only [FiniteList,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at distinct
    have nd := distinct.1.map_on (f:=rel f)
      (fun x mx y my r => relInj hf.1 (distinct.2 x mx) (distinct.2 y my) r)
    rw [List.sum_toFinset c nd,List.map_map]
    rfl
  exact sound shape hf T subset_union_right q acc (fun x mx => mem_union.mpr (Or.inl (u x mx)))
    (startRoom hf sys.q sys.cross u) t
end LP30
