import Within
import LP0
import LP1
import LP2
import LP3
import LP4
import LP5
import LP6
import LP7
import LP8
import LP9
import LP10
import LP11
import LP12
import LP13
import LP14

open Finset F5
namespace LP30
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
theorem derived {S : Finset V} {P Q : Family} (sys : System S P Q 11)
    (p : P.card=4) (q : Q.card=25) (shape : Shape S (P ∪ Q)) :
    Listed 11 S (P ∪ Q) cat := by
  obtain ⟨s,m,rep⟩ := firstFour sys.p p
  simp only [lev11_4,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact route sys p q shape rep (by decide +kernel) rfl cert0
  · exact route sys p q shape rep (by decide +kernel) rfl cert1
  · exact route sys p q shape rep (by decide +kernel) rfl cert2
  · exact route sys p q shape rep (by decide +kernel) rfl cert3
  · exact route sys p q shape rep (by decide +kernel) rfl cert4
  · exact route sys p q shape rep (by decide +kernel) rfl cert5
  · exact route sys p q shape rep (by decide +kernel) rfl cert6
  · exact route sys p q shape rep (by decide +kernel) rfl cert7
  · exact route sys p q shape rep (by decide +kernel) rfl cert8
  · exact route sys p q shape rep (by decide +kernel) rfl cert9
  · exact route sys p q shape rep (by decide +kernel) rfl cert10
  · exact route sys p q shape rep (by decide +kernel) rfl cert11
  · exact route sys p q shape rep (by decide +kernel) rfl cert12
  · exact route sys p q shape rep (by decide +kernel) rfl cert13
  · exact route sys p q shape rep (by decide +kernel) rfl cert14
#print axioms derived
end LP30
