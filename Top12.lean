import Data30
import Independent
open Finset R2
namespace G30
open F5
set_option maxHeartbeats 20000000
set_option maxRecDepth 25000
def topT0 : Search := .z
theorem topOK0 : searchOK 12 [G30.h0] [61,488,803,916,1202,1349,1610,2246,2330,2641,3209,3620] (candidates 12 4 [61,488,803,916,1202,1349,1610,2246,2330,2641,3209,3620]) 17 topT0 = true := by decide +kernel
def topT1 : Search := .z
theorem topOK1 : searchOK 12 [G30.h0] [94,421,721,906,1256,1305,1574,2402,2601,2836,3141,3218] (candidates 12 4 [94,421,721,906,1256,1305,1574,2402,2601,2836,3141,3218]) 17 topT1 = true := by decide +kernel
def topT2 : Search := .z
theorem topOK2 : searchOK 12 [G30.h0] [118,421,842,1166,1233,1577,1812,2280,2329,2629,2706,3362] (candidates 12 4 [118,421,842,1166,1233,1577,1812,2280,2329,2629,2706,3362]) 17 topT2 = true := by decide +kernel
def topT3 : Search := .z
theorem topOK3 : searchOK 12 [G30.h0] [121,158,738,905,1315,1476,1588,2348,2629,2834,3146,3217] (candidates 12 4 [121,158,738,905,1315,1476,1588,2348,2629,2834,3146,3217]) 17 topT3 = true := by decide +kernel
def topT4 : Search := .z
theorem topOK4 : searchOK 12 [G30.h0] [121,158,850,905,1315,1476,1588,2348,2629,2722,3146,3217] (candidates 12 4 [121,158,850,905,1315,1476,1588,2348,2629,2722,3146,3217]) 17 topT4 = true := by decide +kernel
def topT5 : Search := .z
theorem topOK5 : searchOK 12 [G30.h0] [188,738,782,913,1075,1353,1620,2245,2386,2601,3210,3364] (candidates 12 4 [188,738,782,913,1075,1353,1620,2245,2386,2601,3210,3364]) 17 topT5 = true := by decide +kernel
def topT6 : Search := .z
theorem topOK6 : searchOK 12 [G30.h0] [206,241,868,1301,1322,1618,1673,2377,2450,2588,2595,3236] (candidates 12 4 [206,241,868,1301,1322,1618,1673,2377,2450,2588,2595,3236]) 17 topT6 = true := by decide +kernel
def topT7 : Search := .z
theorem topOK7 : searchOK 12 [G30.h0] [217,362,436,1543,1592,1984,2642,2721,2828,3172,3210,3345] (candidates 12 4 [217,362,436,1543,1592,1984,2642,2721,2828,3172,3210,3345]) 17 topT7 = true := by decide +kernel
def topT8 : Search := .z
theorem topOK8 : searchOK 12 [G30.h0] [217,362,436,1549,1648,1922,2582,2728,2881,3107,3268,3352] (candidates 12 4 [217,362,436,1549,1648,1922,2582,2728,2881,3107,3268,3352]) 17 topT8 = true := by decide +kernel
def topT9 : Search := .z
theorem topOK9 : searchOK 12 [G30.h0] [409,614,1114,1349,1442,1577,1684,2213,2326,2408,2641,2698] (candidates 12 4 [409,614,1114,1349,1442,1577,1684,2213,2326,2408,2641,2698]) 17 topT9 = true := by decide +kernel
def topT10 : Search := (.b 3096 (.b 3075 (.b 2944 (.b 2608 (.b 2566 (.b 1856 (.b 1576 (.b 1541 (.b 432 (.b 390 (.b 360 (.b 325 (.b 216 (.b 195 (.b 54 (.b 45 (.b 27 (.w 54405737350281 146241832007331 0) (.b 3264 (.w 183706894494501 47788541366676 0) .z)) (.b 3264 (.b 27 (.w 184879940659476 135421988198676 0) .z) .z)) (.b 3264 (.b 45 (.b 27 (.w 202471842609411 201391931197761 0) .z) .z) .z)) (.b 3264 (.b 54 (.b 45 (.b 27 (.w 180421197314856 47762274660756 0) .z) .z) .z) .z)) (.b 3264 (.b 195 (.b 54 (.b 45 (.b 27 (.w 177328770714456 47762269357731 0) .z) .z) .z) .z) .z)) (.b 3264 (.b 216 (.b 195 (.b 54 (.b 45 (.b 27 (.w 181594243479831 135411823687956 0) .z) .z) .z) .z) .z) .z)) (.b 3264 (.b 325 (.b 216 (.b 195 (.b 54 (.b 45 (.b 27 (.w 178501816879431 135411822316131 0) .z) .z) .z) .z) .z) .z) .z)) (.b 3264 (.b 360 (.b 325 (.b 216 (.b 195 (.b 54 (.b 45 (.b 27 (.w 199186145429766 201383779461441 0) .z) .z) .z) .z) .z) .z) .z) .z)) (.b 3264 (.b 390 (.b 360 (.b 325 (.b 216 (.b 195 (.b 54 (.b 45 (.b 27 (.w 196093718829366 201383778458166 0) .z) .z) .z) .z) .z) .z) .z) .z) .z)) (.b 3264 (.b 432 (.b 390 (.b 360 (.b 325 (.b 216 (.b 195 (.b 54 (.b 45 (.b 27 (.w 111228724721691 6057978378516 0) .z) .z) .z) .z) .z) .z) .z) .z) .z) .z)) (.b 3264 (.b 1541 (.b 432 (.b 390 (.b 360 (.b 325 (.b 216 (.b 195 (.b 54 (.b 45 (.b 27 (.w 108136298121291 6057977006691 0) .z) .z) .z) .z) .z) .z) .z) .z) .z) .z) .z)) (.b 3264 (.b 1576 (.b 1541 (.b 432 (.b 390 (.b 360 (.b 325 (.b 216 (.b 195 (.b 54 (.b 45 (.b 27 (.w 55565093307771 6086306806371 0) .z) .z) .z) .z) .z) .z) .z) .z) .z) .z) .z) .z)) (.b 3264 (.b 1856 (.b 1576 (.b 1541 (.b 432 (.b 390 (.b 360 (.b 325 (.b 216 (.b 195 (.b 54 (.b 45 (.b 27 (.w 128820626671626 88522356910401 0) .z) .z) .z) .z) .z) .z) .z) .z) .z) .z) .z) .z) .z)) (.b 3264 (.b 2566 (.b 1856 (.b 1576 (.b 1541 (.b 432 (.b 390 (.b 360 (.b 325 (.b 216 (.b 195 (.b 54 (.b 45 (.b 27 (.w 125728200071226 88522355907126 0) .z) .z) .z) .z) .z) .z) .z) .z) .z) .z) .z) .z) .z) .z)) (.b 3264 (.b 2608 (.b 2566 (.b 1856 (.b 1576 (.b 1541 (.b 432 (.b 390 (.b 360 (.b 325 (.b 216 (.b 195 (.b 54 (.b 45 (.b 27 (.w 73156995257706 88550434110006 0) .z) .z) .z) .z) .z) .z) .z) .z) .z) .z) .z) .z) .z) .z) .z)) (.b 3264 (.b 2944 (.b 2608 (.b 2566 (.b 1856 (.b 1576 (.b 1541 (.b 432 (.b 390 (.b 360 (.b 325 (.b 216 (.b 195 (.b 54 (.b 45 (.b 27 (.w 110069368764201 146265839645076 0) .z) .z) .z) .z) .z) .z) .z) .z) .z) .z) .z) .z) .z) .z) .z) .z)) (.b 3264 (.b 3075 (.b 2944 (.b 2608 (.b 2566 (.b 1856 (.b 1576 (.b 1541 (.b 432 (.b 390 (.b 360 (.b 325 (.b 216 (.b 195 (.b 54 (.b 45 (.b 27 (.w 106976942163801 146265834342051 0) .z) .z) .z) .z) .z) .z) .z) .z) .z) .z) .z) .z) .z) .z) .z) .z) .z))
theorem topOK10 : searchOK 12 [G30.h0] [740,796,803,1102,1137,1417,1682,2197,2218,2386,2633,3364] (candidates 12 4 [740,796,803,1102,1137,1417,1682,2197,2218,2386,2633,3364]) 17 topT10 = true := by decide +kernel
theorem finish12 : ∀ s ∈ base12, ∀ {S : Finset F5.V} {P Q : Family},
    System S P Q 12 → Q.card=17 → Present 12 S P s → Listed 12 S (P ∪ Q) [G30.h0] := by
  intro s h
  simp only [base12,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · intro S P Q h c a;exact finalStep h a c topOK0
  · intro S P Q h c a;exact finalStep h a c topOK1
  · intro S P Q h c a;exact finalStep h a c topOK2
  · intro S P Q h c a;exact finalStep h a c topOK3
  · intro S P Q h c a;exact finalStep h a c topOK4
  · intro S P Q h c a;exact finalStep h a c topOK5
  · intro S P Q h c a;exact finalStep h a c topOK6
  · intro S P Q h c a;exact finalStep h a c topOK7
  · intro S P Q h c a;exact finalStep h a c topOK8
  · intro S P Q h c a;exact finalStep h a c topOK9
  · intro S P Q h c a;exact finalStep h a c topOK10

theorem top12 {S : Finset F5.V} {P Q : Family} (h : System S P Q 12)
    (p : P.card=12) (q : Q.card=17) : Present 12 S (P ∪ Q) G30.h0 := by
  obtain ⟨T,sub,t⟩ := star12 h.p p
  obtain ⟨s,m,r⟩ := classify12 t
  obtain ⟨u,mu,v⟩ := pick12 s m h.p p (presentMono r sub)
  obtain ⟨w,mw,q⟩ := finish12 u mu h q v
  rwa [List.mem_singleton.mp mw] at q
#print axioms top12
end G30

