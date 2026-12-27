import LinkTree
open F5 Finset
namespace Cross13
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

/-- A framed problem has prior blocks L and expressly excluded masks A.
    A local automorphism of the two lists suffices for orbit branching. -/
def Touch (f : Fin 12 → V) (Q : Family) (L : Bucket) :=
  ∀ v ∈ L, ∀ u ∈ Q, (u ∩ rel f v).card ≤ 2
def Avoid (f : Fin 12 → V) (Q : Family) (A : Bucket) :=
  ∀ v ∈ A, rel f v ∉ Q

def Frame (k : ℕ) (L A : Bucket) (e s : ℕ) : Prop :=
  ∀ (X : Finset V), X.card=12 → ∀ (f : Fin 12 → V), Labels X f →
  ∀ Q : Family, (∀ u ∈ Q, u ⊆ X ∧ 4≤u.card ∧ u.card≤k) → apart Q →
  Touch f Q L → Avoid f Q A → e≤mass 4 Q → s≤mass 3 Q → False

def stamps (A : Bucket) : ℕ := A.foldr (fun u a => (1 <<< u) ||| a) 0
def region (k : ℕ) (L A : Bucket) := del (pool k L) (stamps A)

variable {X : Finset V} {f : Fin 12 → V} {m k e s x : ℕ} {Q : Family} {L A Y : Bucket}

theorem stamped {i : ℕ} (h : (stamps A).testBit i = true) : i ∈ A := by
  induction A with
  | nil => simp [stamps] at h
  | cons v A ih =>
    change ((1 <<< v) ||| stamps A).testBit i = true at h
    rw [Nat.one_shiftLeft,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at h
    rcases h with rfl|t
    · exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (ih t)

theorem frame (h : Refuted (region k L A) e s) : Frame k L A e s := by
  intro X hx f hf Q size ap t av b c
  let F := (L.map (rel f)).toFinset
  have r : already f F L := fun i mi => List.mem_toFinset.mpr (List.mem_map.mpr ⟨i,mi,rfl⟩)
  have cross (u) (mu : u ∈ Q) (v) (mv : v ∈ F) : (u ∩ v).card ≤ 2 := by
    obtain ⟨j,mj,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mv)
    exact t _ mj _ mu
  have a := assign hf hx size cross r
  apply h f hf.1 Q ap _ b c
  intro u mu
  obtain ⟨i,hi,r,rfl⟩ := a _ mu
  exact ⟨i,hi,delBit.mpr ⟨r,Bool.eq_false_iff.mpr (fun h => av _ (stamped h) mu)⟩,rfl⟩

def linkMap (p : ℕ) (L : Bucket) : Bucket → ℕ → Bool
  | [], _ => true
  | j::js, z => (L[z &&& 255]?).any (moved 12 p j) && linkMap p L js (z >>> 8)

theorem imageMember {p z : ℕ} (hf : Labels X f) (r : Function.Injective (rho 12 p))
    (ok : linkMap p L A z) (i : ℕ) (hi : i ∈ A) :
    ∃ j ∈ L, rel (f ∘ rho 12 p) i = rel f j := by
  induction A generalizing z with
  | nil => simp at hi
  | cons w A ih =>
    rw [linkMap,Bool.and_eq_true] at ok
    rcases List.mem_cons.mp hi with rfl|m
    · cases u : L[z &&& 255]? with
      | none => simp [u] at ok
      | some y =>
        have e : moved 12 p i y := by simpa [u] using ok.1
        refine ⟨y,List.mem_of_getElem? u,?_⟩
        rw [rel,← image_image,moveSet r e,rel]
    exact ih ok.2 m

/-- The trace records the permutation and its inverse, then the maps on
    the prior and excluded lists, respectively. -/
def accepts (x : ℕ) (L A : Bucket) (u z : ℕ) :=
  let p := z &&& 281474976710655
  let q := (z >>> 48) &&& 281474976710655
  goodPerm 12 p q && moved 12 p x u &&
    linkMap p L L (z >>> 96) && linkMap p A A (z >>> (96+8*L.length))

def moves (x : ℕ) (L A : Bucket) : Bucket → Bucket → Bool
  | [], _ => true
  | _::_, [] => false
  | u::us, z::zs => accepts x L A u z && moves x L A us zs

theorem supplied {T : Bucket} (ok : moves x L A Y T) {u} (mu : u ∈ Y) :
    ∃ z, accepts x L A u z = true := by
  induction Y generalizing T with
  | nil => simp at mu
  | cons j js ih =>
    cases T with
    | nil => simp [moves] at ok
    | cons z zs =>
      rw [moves,Bool.and_eq_true] at ok
      rcases List.mem_cons.mp mu with rfl|t
      · exact ⟨z,ok.1⟩
      exact ih ok.2 t

theorem inFrame
    (inside : Frame k (x::L) A (e-(pop x 12-4)) (s-(pop x 12-3)))
    (hx : X.card=12) (hf : Labels X f) (size : ∀ u ∈ Q,u ⊆ X ∧ 4≤u.card ∧ u.card≤k)
    (ap : apart Q) (t : Touch f Q L) (av : Avoid f Q A)
    (b : e≤mass 4 Q) (c : s≤mass 3 Q) (mi : rel f x ∈ Q) : False := by
  apply inside X hx f hf (Q.erase (rel f x))
  · exact fun u mu => size u (mem_erase.mp mu).2
  · exact fun u mu v mv => ap u (mem_erase.mp mu).2 v (mem_erase.mp mv).2
  · intro v mv u mu
    rcases List.mem_cons.mp mv with rfl|m
    · exact ap _ (mem_erase.mp mu).2 _ mi (mem_erase.mp mu).1
    exact t v m u (mem_erase.mp mu).2
  · exact fun v mv h => av _ mv (mem_erase.mp h).2
  · have := dropMass (r:=4) hf.1 mi;omega
  · have := dropMass (r:=3) hf.1 mi;omega

theorem orbit {T : Bucket}
    (ok : moves x L A Y T)
    (inside : Frame k (x::L) A (e-(pop x 12-4)) (s-(pop x 12-3)))
    (outside : Frame k L (Y++A) e s) : Frame k L A e s := by
  intro X hx f hf Q size ap t av b c
  apply outside X hx f hf Q size ap t _ b c
  intro i mi m
  rcases List.mem_append.mp mi with l|r
  · obtain ⟨z,h⟩ := supplied ok l
    simp only [accepts,Bool.and_eq_true] at h
    let p := z &&& 281474976710655
    have r : Function.Injective (rho 12 p) := permOk h.1.1.1
    have labels : Labels X (f ∘ rho 12 p) := ⟨hf.1.comp r,fun i => hf.2 _⟩
    apply inFrame inside hx labels size ap _ _ b c
    · rw [rel,← image_image,moveSet r h.1.1.2]
      exact m
    · intro v mv
      obtain ⟨j,mj,q⟩ := imageMember hf r h.1.2 v mv
      rw [q]
      exact t _ mj
    · intro v mv
      obtain ⟨j,mj,q⟩ := imageMember hf r h.2 v mv
      rw [q]
      exact av _ mj
  exact av _ r m

theorem first {F : Family}
    (h : Frame k L [] e s) (hx : X.card=12) (p : Present 12 X F L)
    (size : ∀ u ∈ Q,u ⊆ X ∧ 4≤u.card ∧ u.card≤k) (ap : apart Q)
    (co : ∀ u ∈ Q, ∀ v ∈ F, (u ∩ v).card ≤ 2)
    (b : e≤mass 4 Q) (c : s≤mass 3 Q) : False := by
  obtain ⟨f,hf,p⟩ := p
  exact h X hx f hf Q size ap (fun v mv u mu => co _ mu _ (p v mv)) (by simp [Avoid]) b c

#print axioms frame
#print axioms orbit
end Cross13
