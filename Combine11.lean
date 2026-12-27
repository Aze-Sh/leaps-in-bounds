import Exclude11
open Finset Quick
open F5 (Bucket Bins conflicts has3 pop)
open Even (Legal Firm Passes Reward Small)
namespace Bit11
set_option maxHeartbeats 550000
set_option maxRecDepth 20000
variable {D Y R : Bucket} {C : Bins} {n p g r w k : ℕ}

theorem fpart {x : ℕ} (v : Safe D Y (I11.pix p x) (pop (I11.pix p x) 28-10))
    (h : fall D Y p R) : fall D Y p (x::R) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl|m
  · exact v
  exact h a m

theorem fend : fall D Y p [] := by intro i m;simp at m

theorem rpart {rs : List (ℕ×ℕ)} (v : Safe D Y r w) (h : Roots D Y rs) :
    Roots D Y ((r,w)::rs) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl|m
  · exact v
  exact h a m

theorem rend : Roots D Y [] := by intro i m;simp at m

theorem useOld {W : Bucket} (lim : w≤16) (sm : Even.Small D)
    (c : Even.paint D (Even.group D Y r) W (16-w+1))
    (bonus : W.all fun v=>decide (v<2^(16-w))) : Safe D Y r w :=
  ⟨lim,sharpen sm c bonus⟩

#print axioms useOld
end Bit11
