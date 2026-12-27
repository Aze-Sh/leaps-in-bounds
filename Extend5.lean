import Search5
open Finset Z R2
namespace F5
set_option maxHeartbeats 1200000
def AllOf (b : Bool) (n : ℕ) (S : Finset V) (P : Family) :=
  fixed n 5 S P ∧ 5 ≤ P.card ∧ (b = true → ∃ x ∈ S, ∀ u ∈ P, x ∈ u)
def allowed (n : ℕ) (b : Bool) (s : Bucket) (x : ℕ) :=
  !b || (List.finRange n).any fun i => (x::s).all (fun y => y.testBit i.val)
def nexts (n : ℕ) (b : Bool) (s : Bucket) := (candidates n 5 s).filter (allowed n b s)
def arcs (n : ℕ) (s : Bucket) (cat : Bins) : Bucket → List Link → Bool
| [], _ => true
| _::_, [] => false
| x::xs, u::us => checkMove n (x::s) cat u && arcs n s cat xs us

variable {n k : ℕ} {S : Finset V} {P Q F : Family} {f : Fin n → V} {b : Bool} {s p : Bucket} {cat : Bins}
theorem nextOk {l : Bucket} {us : List Link} (v : arcs n s cat l us)
    (x) (mx : x ∈ l) : ∃ u, checkMove n (x::s) cat u = true := by
  induction l generalizing us with
  | nil => simp at mx
  | cons y ys ih =>
    cases us with
    | nil => simp [arcs] at v
    | cons u t =>
      rw [arcs,Bool.and_eq_true] at v
      rcases List.mem_cons.mp mx with rfl|a
      · exact ⟨u,v.1⟩
      exact ih v.2 a

def Complete (b : Bool) (n : ℕ) (cat : Bins) (s : Bucket) :=
   ∀ (S : Finset V) (P : Family), AllOf b n S P → Present n S P s → Listed n S P cat

theorem extend {roots : Bins} (l : List Link) (len : s.length < 5)
    (t : arcs n s cat (nexts n b s) l) (good : ∀ v ∈ cat, Complete b n roots v) :
    Complete b n roots s := by
  intro S F h q
  obtain ⟨f,hf,pf⟩ := q
  have sz : (s.map (rel f)).toFinset.card < F.card := by
    have g := List.toFinset_card_le (s.map (rel f))
    rw [List.length_map] at g
    exact lt_of_le_of_lt g (lt_of_lt_of_le len h.2.1)
  obtain ⟨u,mu,ne⟩ := exists_mem_notMem_of_card_lt_card sz
  obtain ⟨x,mx,e⟩ := mkLabel hf h.1.1 (h.1.2.2 _ mu).1 (h.1.2.2 _ mu).2
  have p : already f F (x::s) := by
    intro y my
    rcases List.mem_cons.mp my with rfl|a
    · rwa [e]
    exact pf _ a
  have a : allowed n b s x = true := by
    cases eq : b
    · simp [allowed]
    obtain ⟨v,mv,vh⟩ := h.2.2 eq
    obtain ⟨i,_,rfl⟩ := mem_image.mp (show v ∈ univ.image f by rw [whole hf h.1.1];exact mv)
    rw [allowed,Bool.or_eq_true]
    refine Or.inr (List.any_eq_true.mpr ⟨i,List.mem_finRange _,List.all_eq_true.mpr ?_⟩)
    intro y my
    have k := vh _ (p y my)
    obtain ⟨j,mj,ji⟩ := mem_image.mp k
    obtain rfl := hf.1 ji
    exact (mem_filter.mp mj).2
  have c : x ∈ nexts n b s :=
    List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨mx,List.all_eq_true.mpr (fun y my =>
      (passOk hf.1 x y).mpr (by
        rw [e]
        exact h.1.2.1 _ mu _ (pf _ my) (fun eq => ne (List.mem_toFinset.mpr (List.mem_map.mpr ⟨y,my,eq.symm⟩)))))⟩,a⟩
  obtain ⟨w,ok⟩ := nextOk t x c
  obtain ⟨v,mv,k⟩ := moveOk hf p ok
  exact good _ mv _ _ h k

theorem startLabels (e : S.card=n) : ∃ f : Fin n → V, Labels S f := by
  let g := (Fintype.equivFinOfCardEq (show Fintype.card S=n by simpa)).symm
  exact ⟨fun x => (g x).val,⟨fun _ _ h => g.injective (Subtype.ext h), fun x => (g x).property⟩⟩
theorem listedOf (g : Complete b n cat []) (a : AllOf b n S P) : Listed n S P cat := by
  obtain ⟨f,hf⟩ := startLabels a.1.1
  exact g _ _ a ⟨f,hf,by simp⟩

def FiniteList (n : ℕ) (s : Bucket) := decide s.Nodup && s.all fun x => decide (x < 2^n)
theorem howMany (hf : Labels S f) (v : FiniteList n s) :
    (s.map (rel f)).toFinset.card = s.length := by
  simp only [FiniteList,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at v
  have d := v.1.map_on (f:=rel f) (by
    intro a ma b mb eq
    exact relInj hf.1 (v.2 a ma) (v.2 b mb) eq)
  rw [List.toFinset_card_of_nodup d,List.length_map]

theorem fifth (T : Search) (h : fixed n 5 S P) (c : P.card=12)
    (a : Present n S P s) (e : FiniteList n s) (sz : s.length=5)
    (w : searchOK n cat s (candidates n 5 s) 7 T) : Listed n S P cat := by
  obtain ⟨f,hf,v⟩ := a
  let R := (s.map (rel f)).toFinset
  have sub : R ⊆ P := by
    intro u mu
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mu)
    exact v _ mx
  have fixed' : fixed n 5 S (P \ R) :=
    ⟨h.1,fun _ x _ y => h.2.1 _ (mem_sdiff.mp x).1 _ (mem_sdiff.mp y).1,
      fun i m => h.2.2 i (mem_sdiff.mp m).1⟩
  have k : (P \ R).card=7 := by
    rw [card_sdiff_of_subset sub,c,show R.card=5 from (howMany hf e).trans sz]
  have r : room f (P \ R) (candidates n 5 s) := by
    apply startRoom (P:=R) hf fixed'
    · intro u mu y my
      exact h.2.1 _ (mem_sdiff.mp mu).1 _ (sub my) (by rintro rfl;exact (mem_sdiff.mp mu).2 my)
    intro u mu
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,mu,rfl⟩)
  exact searchSound hf T fixed'.2.1 sdiff_subset k v r w
end F5
