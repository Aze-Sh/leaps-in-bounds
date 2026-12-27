import Words329
open Finset Quick
open F5 (Bucket Bins conflicts has3 pop)
open Even (Legal Firm Passes Reward Small)
namespace T329
set_option maxHeartbeats 550000
set_option maxRecDepth 20000
variable {D Y R : Bucket} {C : Bins} {n p g r w k : ℕ}

structure Source (D Y : Bucket) (n p g : ℕ) : Prop where
  hd : Even.Small D
  hy : ∀ x∈Y,x<b
  size : Y.length=n
  data : I11.stack 1 Y=p
  price : I11.gains Y=g

theorem sourceOk (ok : I11.input D Y n p g) : Source D Y n p g := by
  simp only [I11.input,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  exact ⟨ok.2,ok.1.2,ok.1.1.1.1,ok.1.1.1.2,ok.1.1.2⟩

theorem sourceMap (s : Source D Y n p g) : (List.range n).map (I11.pix p)=Y := by
  rw [←s.size,←s.data]
  exact pixStack s.hy

theorem sourcePrice (s : Source D Y n p g) :
    g=pack (List.range n) (fun i=>pop (I11.pix p i) 28-10) := by
  have z : I11.gains Y=pack Y (fun y=>pop y 28-10) := by
    unfold I11.gains pack
    simp only [sameStack,samePop]
  rw [←s.price,z,←packMap (List.range n) (I11.pix p) (fun y=>pop y 28-10),sourceMap s]

theorem packScale {α : Type} (L : List α) (f : α→ℕ) (d : ℕ) :
    pack L f*d=pack L (fun i=>f i*d) := by
  induction L with
  | nil => simp [pack,stack]
  | cons a l ih =>
    rw [packCons,packCons,←ih]
    ring

def hidden (D : Bucket) (p r i : ℕ) := if conflicts D r (I11.pix p i) then base-1 else 0

theorem activeOk (s : Source D Y n p g) (small : r<b) :
    I11.active D n p r=pack (List.range n) (hidden D p r) := by
  let T := Y.map fun v=>(r,v)
  have mt (q) (_ : q∈T) : Quick.A q<b := by
    have h : q.1=r := by
      obtain ⟨x,_,e⟩ := List.mem_map.mp ‹q∈T›
      rw [←e]
    exact Nat.and_le_left.trans_lt (h ▸ small)
  have a := Quick.foldHits mt s.hd
  have data : pack Y (fun x=>x)=p := by
    simp [pack,←s.data,sameStack]
  have h : pack T Quick.A=p &&& (unit n*r) := by
    rw [←data,←s.size,←packUnit,packAnd (fun x mx=>(s.hy x mx).trans (by decide:b<base))
        (fun _ _=>small.trans (by decide:b<base))]
    unfold T
    rw [packMap]
    apply packCongr
    intro v _
    exact Nat.and_comm r v
  let occ (x : ℕ) := if conflicts D r x then 1 else 0
  have st : pack T (status D) = pack Y occ*b := by
    unfold T
    rw [packMap,packScale]
    apply packCongr
    intro v _
    simp [status,occ]
  have sz : T.length=n := by simp [T,s.size]
  rw [h,sz,st] at a
  change (D.foldr (fun z v=>hit (p &&& (unit n*r)) (unit n)
    (unit n*(b-1)) z ||| v) 0)/b*(base-1) = _
  rw [a,Nat.mul_div_cancel _ (by decide : 0<b),packScale,
      ←sourceMap s,packMap]
  apply packCongr
  intro i _
  unfold occ hidden
  split <;> simp
#print axioms activeOk
end T329
