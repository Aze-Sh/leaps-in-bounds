import ZBVote
open Finset Wider
open F5 (Bucket Bins pop)
open G30 (mask conflicts)
namespace Narrow
open G30 (Pt)
set_option maxHeartbeats 2800000
set_option maxRecDepth 9000
variable {N H m r n w cap t : ℕ} {D Y L : Bucket} {G : Bins}
  {J : Finset Pt} {g : Pt → ℕ} {p : Pt → ℕ}

def inspect (D : Bucket) (N H m r n w t cap : ℕ) (G : Bins) :=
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
     allHit (r::D) (a.map (item N)) (a.map (item N))))

def SoundGroups (D : Bucket) (Y : Bucket) (G : Bins) : Prop :=
  ∀ L ∈ G, (∀ i ∈ L, i<Y.length) ∧ allHit D (tail Y L) (tail Y L) = true

theorem independentSum (hd : Wider.Small D) (s : Wider.Small Y) (p0 : Clean D J g)
    (sound : SoundGroups D Y G) (v : ∀ x ∈ J, item (values Y) (p x)=g x) :
    ∑ x ∈ J, gain G (p x) ≤ G.length := by
  induction G with
  | nil => simp [gain]
  | cons a l ih =>
    obtain ⟨lt,check⟩ := sound a (by simp)
    have htail := ih (fun z mz => sound _ (by simp [mz]))
    have h (x) (m : x ∈ tail Y a) : x < b := by
      obtain ⟨i,mi,rfl⟩ := List.mem_map.mp m
      rw [entry s (lt _ mi)]
      exact s _ (List.getElem_mem _)
    have unique : (J.filter fun x => p x ∈ a).card≤1 := by
      apply card_le_one.mpr
      intro i mi j mj
      obtain ⟨im,ia⟩ := mem_filter.mp mi
      obtain ⟨jm,ja⟩ := mem_filter.mp mj
      by_contra ne
      have z := gridSound h h hd check _ (List.mem_map.mpr ⟨_,ia,v i im⟩)
        _ (List.mem_map.mpr ⟨_,ja,v j jm⟩)
      obtain ⟨b,mb,q⟩ := List.any_eq_true.mp z
      exact (p0.2.1 _ im _ jm ne _ mb).not_gt
        (G30.large (Nat.and_le_left.trans_lt (Nat.and_le_left.trans_lt (p0.1 i im))) q)
    have h1 (i) (_ : i ∈ J) :
        gain (a::l) (p i) = gain l (p i) + if p i ∈ a then 1 else 0 := by
      by_cases z : p i ∈ a <;> simp [gain,z]
    rw [sum_congr rfl h1,sum_add_distrib,← card_filter,List.length_cons]
    exact Nat.add_le_add htail unique

theorem peelMany (hd : Wider.Small D) (s : Wider.Small Y)
    (a : inspect D (values Y) (high Y) Y.length r n w t cap G)
    (rest : Blocked D Y cap t) : Blocked D Y cap n := by
  intro J g pc act
  simp only [inspect,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,List.mem_range,beq_iff_eq] at a
  obtain ⟨⟨⟨⟨⟨⟨rb,wc⟩,tn⟩,nl⟩,low⟩,paid⟩,⟨cnt,sm⟩,rows⟩ := a
  by_cases early : Active Y t J g
  · exact rest _ _ pc early
  unfold Active at early
  push Not at early
  obtain ⟨i,mi,ex⟩ := early
  choose! p lt eq using act
  have large : t≤p i := by by_contra! l;exact ex _ l (eq i mi)
  have choice := low (p i-t) (by have := lt i mi;omega)
  rw [show t+(p i-t)=p i by omega,eq _ mi] at choice
  obtain ⟨legal,apart⟩ := addGuard pc mi choice.1
  have valid : SoundGroups (r::D) Y G := rows
  have h := independentSum (D:=r::D) (p:=p)
    (by intro z m;rcases List.mem_cons.mp m with rfl|m;exact rb;exact hd _ m)
    s legal valid (fun x mx => eq _ (mem_erase.mp mx).2)
  have cover (j) (mj : j ∈ J.erase i) : pop (g j) 29-11 ≤ gain G (p j) := by
    have jm := (mem_erase.mp mj).2
    have a := lt _ jm
    have l := a.trans_le nl
    have b := congrArg (fun y : ℕ => y.testBit (idx (p j))) paid
    rw [Nat.testBit_and,wholeBit a,Bool.true_and,Nat.testBit_or,Bool.or_eq_true] at b
    have e : Y[p j] = g j := (entry s l).symm.trans (eq j jm)
    rcases b with hit|done
    · have v := hitBit hd s rb l hit
      rw [e,apart _ mj] at v
      contradiction
    have t := gainOK (fun L m => (valid L m).1) sm l done
    rw [e] at t
    exact t
  have z := (sum_le_sum cover).trans (h.trans cnt)
  rw [← add_sum_erase _ _ mi]
  unfold need at choice
  omega
#print axioms peelMany
end Narrow
