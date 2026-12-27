import CompactGrid
open Finset Quick
open F5 (Bucket Bins)
namespace Stripe
set_option maxHeartbeats 2000000
def compactInspect (D : Bucket) (N H m r n w t cap : ℕ) (G : Bins) :=
  let full := unit n*b
  let u := unit m
  let block := (u*r) &&& N
  let cl := D.foldr (fun z v => hit block u (u*(b-1)) z ||| v) 0
  let pay := votes G + H
  (decide (r<b) && decide (w≤cap) && decide (t≤n) && decide (n≤m)) &&
  (List.range (n-t)).all (fun j =>
      let v := item N (t+j)
      (r &&& v == r) && decide (need v ≤ w)) &&
  ((full &&& (cl ||| pay)) == full) &&
  ((decide (G.length≤cap-w) && decide (G.length<b)) && G.all (fun a => a.all (fun j => decide (j<m)) &&
     passes (r::D) (a.map (item N)) (a.map (item N))))


def labels : ℕ → ℕ → Bucket
 | 0,_ => []
 | n+1,x => (x &&& 65535)::labels n (x >>> 16)

theorem sameTest (D : Bucket) (N H m r n w t cap : ℕ) (G : Bins) :
    compactInspect D N H m r n w t cap G = inspect D N H m r n w t cap G := by
  simp only [compactInspect,inspect,passSame]

theorem singleStep {D Y : Bucket} {N H m r n w t cap : ℕ} {G : Bins}
    (hd : Even.Small D) (sm : Even.Small Y) (ev : N=values Y) (eh : H=high Y) (el : m=Y.length)
    (check : compactInspect D N H m r n w t cap G)
    (rest : Blocked D Y cap t) : Blocked D Y cap n := by
  rw [sameTest,ev,eh,el] at check
  exact peelMany hd sm check rest
end Stripe
