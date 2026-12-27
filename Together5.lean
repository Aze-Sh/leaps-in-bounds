import AllTables
import Class11
import Class12
import SolveU5
import SolveS5
import SolveW5
import MixedCert
import Case12
open Finset Z R2
namespace F5
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
variable {S : Finset V} {P Q : Family}
theorem done11a : ∀ s ∈ seeds11, ∀ {S : Finset V} {P Q : Family}, System S P Q 11 → Q.card=23 → (∀ x ∈ S, ∃ u ∈ Q, x ∈ u) → Present 11 S P s → Listed 11 S (P ∪ Q) goals11 := by
  intro s h
  simp only [seeds11,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · intro S P Q sys c cov rep; exact finalStep sys rep c okU0
  · intro S P Q sys c cov rep; exact finalStep sys rep c okU1
  · intro S P Q sys c cov rep; exact finalStep sys rep c okU2
  · intro S P Q sys c cov rep; exact finalStep sys rep c okU3
  · intro S P Q sys c cov rep; exact finalStep sys rep c okU4
  · intro S P Q sys c cov rep; exact finalStep sys rep c okU5
  · intro S P Q sys c cov rep; exact finalStep sys rep c okU6
  · intro S P Q sys c cov rep; exact finalStep sys rep c okU7
  · intro S P Q sys c cov rep; exact finalStep sys rep c okU8
  · intro S P Q sys c cov rep; exact finalStep sys rep c okU9
  · intro S P Q sys c cov rep; exact finalStep sys rep c okU10
  · intro S P Q sys c cov rep; exact finalStep sys rep c okU11
  · intro S P Q sys c cov rep; exact finalStep sys rep c okU12
  · intro S P Q sys c cov rep; exact finalStep sys rep c okU13
  · intro S P Q sys c cov rep; exact finalStep sys rep c okU14
  · intro S P Q sys c cov rep; exact finalStep sys rep c okU15
  · intro S P Q sys c cov rep; exact finalStep sys rep c okU16
  · intro S P Q sys c cov rep; exact finalStep sys rep c okU17
  · intro S P Q sys c cov rep; exact finalStep sys rep c okU18
  · intro S P Q sys c cov rep; exact finalStep sys rep c okU19
  · intro S P Q sys c cov rep; exact finalStep sys rep c okU20
  · intro S P Q sys c cov rep; exact finalStep sys rep c okU21
  · intro S P Q sys c cov rep; exact finalStep sys rep c okU22
  · intro S P Q sys c cov rep; exact finalStep sys rep c okU23
  · intro S P Q sys c cov rep; exact (noCover sys rep cov (by decide : 0<11) missU24).elim
  · intro S P Q sys c cov rep; exact finalStep sys rep c okU25
  · intro S P Q sys c cov rep; exact finalStep sys rep c okU26
  · intro S P Q sys c cov rep; exact finalStep sys rep c okU27
  · intro S P Q sys c cov rep; exact finalStep sys rep c okU28

theorem done11 : Small11 := by
  intro S P Q h p q cov
  obtain ⟨s,m,rep⟩ := classify11 (P:=P) (S:=S) ⟨h.p,p.ge,by simp⟩
  obtain ⟨u,mu,v⟩ := done11a s m h q cov rep
  simp only [goals11,List.mem_singleton] at mu
  subst u
  exact v
theorem pick12 : ∀ s ∈ stars12, ∀ {S : Finset V} {P : Family}, fixed 12 5 S P → P.card=12 → Present 12 S P s → Listed 12 S P base12 := by
  intro s h
  simp only [stars12,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · intro S P h c v;exact fifth trS0 h c v (by decide +kernel) rfl okS0
  · intro S P h c v;exact fifth trS1 h c v (by decide +kernel) rfl okS1
  · intro S P h c v;exact fifth trS2 h c v (by decide +kernel) rfl okS2
theorem done12a : ∀ s ∈ base12, ∀ {S : Finset V} {P Q : Family}, System S P Q 12 → Q.card=16 → Present 12 S P s → Listed 12 S (P ∪ Q) goals12 := by
  intro s h
  simp only [base12,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · intro S P Q sys c rep; exact finalStep sys rep c okW0
  · intro S P Q sys c rep; exact finalStep sys rep c okW1
  · intro S P Q sys c rep; exact finalStep sys rep c okW2
  · intro S P Q sys c rep; exact finalStep sys rep c okW3
  · intro S P Q sys c rep; exact finalStep sys rep c okW4
  · intro S P Q sys c rep; exact finalStep sys rep c okW5
  · intro S P Q sys c rep; exact finalStep sys rep c okW6
  · intro S P Q sys c rep; exact finalStep sys rep c okW7
  · intro S P Q sys c rep; exact finalStep sys rep c okW8
  · intro S P Q sys c rep; exact finalStep sys rep c okW9
  · intro S P Q sys c rep; exact finalStep sys rep c okW10

theorem done12 : Small12 := by
  intro S P Q h p q
  obtain ⟨T,sub,t⟩ := star12 h.p p
  obtain ⟨s,m,r⟩ := classify12 t
  obtain ⟨u,mu,v⟩ := pick12 s m h.p p (presentMono r sub)
  obtain ⟨z,mz,w⟩ := done12a u mu h q v
  simp only [goals12,List.mem_cons,List.not_mem_nil,or_false] at mz
  rcases mz with rfl|rfl|rfl|rfl|rfl
  · exact Or.inl w
  · exact Or.inr (Or.inl w)
  · exact Or.inr (Or.inr (Or.inl w))
  · exact Or.inr (Or.inr (Or.inr (Or.inl w)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr w)))

theorem almost (g : NoMixed) : Frozen29.Target :=
  new29 (case11 done11 allTables) (case12 g done12 allTables)
#print axioms almost
#print axioms done11
#print axioms done12
end F5
