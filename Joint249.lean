import Simples
import FamilyLists
import ScreenGroup31
import ScreenGroup32
namespace Ribbon
open F5 (Bucket Bins)
set_option maxHeartbeats 250000000
set_option maxRecDepth 125000
def dd249 : Bucket := Quick.dd249
def yy249 : Bucket := Quick.yy249
theorem iso249 : Span.HOK 12 Fast.src249 dd249 [] := by decide +kernel
theorem smallD249 : Tall.Small dd249 := by
  have a : dd249.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY249 : Tall.Small yy249 := by
  have a : yy249.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan249 : Tall.Proof := (.done [2,2,8,8,1,2,1,2,2,2,8,2,2,2,2,8,8,8,4,1,2,8,2,2,2,1,4,1,4,1,8,4,1,1,1,1,1,1,1,2,2,1,1,2,1,2,2,1,2,1,4,4,2,4,1,8,1,1,1,1,1,8,8,8,2,2,2,2,2,2,8,8,1,8,4,1,2,2,2,4,8,1,2,8,8,8,8,4,1,4,8,8,1,4,8,8,8,2,8,8,4,4,4,4,1,1,1,1,1,1,1,1,1,1,4,4,4,4,2,2,1,2,1,1,1,2,4,1,3,2,1,2,2,1,1,2,4,1,2,4,2,2,1,1,1,1,2,1,4,1,1,4,4,4,1,4,1])
theorem col249 : Tall.check dd249 (yy249.take 157) 5 plan249 := by decide +kernel
theorem blockx249w0 : Blocked dd249 yy249 5 157 := terminal smallY249 (by decide +kernel) (Tall.checkSound smallD249 _ col249)
theorem thin249 : Thin dd249 yy249 5 := finalRows smallY249 blockx249w0
theorem limit249 : Span.Limit 12 5 Fast.src249 := Span.submitDirect iso249 Quick.cover249 thin249
#print axioms limit249
def dd250 : Bucket := Quick.dd250
def yy250 : Bucket := Quick.yy250
theorem iso250 : Span.HOK 12 Fast.src250 dd250 [] := by decide +kernel
theorem smallD250 : Tall.Small dd250 := by
  have a : dd250.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY250 : Tall.Small yy250 := by
  have a : yy250.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan250 : Tall.Proof := (.done [2,2,2,2,1,1,1,2,2,1,2,2,2,2,1,1,1,1,2,2,2,4,4,2,2,2,1,1,1,1,1,1,2,1,1,2,2,2,4,2,2,4,2,1,2,4,2,2,1,4,4,4,4,1,2,4,4,4,4,4,1,2,4,4,4])
theorem col250 : Tall.check dd250 (yy250.take 65) 5 plan250 := by decide +kernel
theorem blockx250w0 : Blocked dd250 yy250 5 65 := terminal smallY250 (by decide +kernel) (Tall.checkSound smallD250 _ col250)
theorem thin250 : Thin dd250 yy250 5 := finalRows smallY250 blockx250w0
theorem limit250 : Span.Limit 12 5 Fast.src250 := Span.submitDirect iso250 Quick.cover250 thin250
#print axioms limit250
def dd251 : Bucket := Quick.dd251
def yy251 : Bucket := Quick.yy251
theorem iso251 : Span.HOK 12 Fast.src251 dd251 [] := by decide +kernel
theorem smallD251 : Tall.Small dd251 := by
  have a : dd251.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY251 : Tall.Small yy251 := by
  have a : yy251.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan251 : Tall.Proof := (.done [1,8,8,1,2,4,1,4,2,4,8,4,4,4,8,4,4,8,4,1,8,2,4,2,4,4,4,8,4,1,1,1,1,8,8,8,1,8,8,1,1,4,2,1,8,4,4,2,2,4,4,1,1,8,8,8,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,3,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,2,8,1,1,1,1,1,1,1,1,4,2,2,4,8,4,8,1,2,1,1,2,2,1,2,1,1,1,2,2,1,2,2,2,2,2,1,1,8,1,1,2,1,1,1,1,1,1,1,1,1,1,2,4,1,2,8,2,8,1,8,1,2,3,1,2,1,1,8,1,1,1,8,1,2,8,2,2,8,2,8,2,1,1,1,1,1,2,3,1,1,1,1,1,1,2,8,8,1,1,2,1,2,1,8,2,2,2,1,8,1,2,2,16,8,2,2,2,8,16,2,2,2,2,1,2,2,2,4,16,1,1,1,1,2,1,1,4,1,2,2,2,2,2,2,2,2,2,1,2,4,1,2,2,1,2,16,2,2,2,2])
theorem col251 : Tall.check dd251 (yy251.take 275) 5 plan251 := by decide +kernel
theorem blockx251w0 : Blocked dd251 yy251 5 275 := terminal smallY251 (by decide +kernel) (Tall.checkSound smallD251 _ col251)
theorem thin251 : Thin dd251 yy251 5 := finalRows smallY251 blockx251w0
theorem limit251 : Span.Limit 12 5 Fast.src251 := Span.submitDirect iso251 Quick.cover251 thin251
#print axioms limit251
def dd252 : Bucket := Quick.dd252
def yy252 : Bucket := Quick.yy252
theorem iso252 : Span.HOK 12 Fast.src252 dd252 [] := by decide +kernel
theorem smallD252 : Tall.Small dd252 := by
  have a : dd252.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY252 : Tall.Small yy252 := by
  have a : yy252.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan252 : Tall.Proof := (.done [1,1,1,1,1,1,1,1,2,1,1,2,2,2,1,2,1,1,1,1,1,1,2,2,1,4,2,1,2,1,2,2,1,2,2,2,2,1,4,2,2,2,1,1,1,1,3,1,1,1,1,2,1,1,1,1,2,1,1,1,4,1,1,1,1,1,1,1,1,4,2,1,4,4,1,1,4,1,2,2,2,2,2,2,2,2,2,2,2,1,1,2,2,4,4,2,2,4,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,4,2,2,2,2,2,2,2,2,2,2,2])
theorem col252 : Tall.check dd252 (yy252.take 125) 5 plan252 := by decide +kernel
theorem blockx252w0 : Blocked dd252 yy252 5 125 := terminal smallY252 (by decide +kernel) (Tall.checkSound smallD252 _ col252)
theorem thin252 : Thin dd252 yy252 5 := finalRows smallY252 blockx252w0
theorem limit252 : Span.Limit 12 5 Fast.src252 := Span.submitDirect iso252 Quick.cover252 thin252
#print axioms limit252
def dd253 : Bucket := Quick.dd253
def yy253 : Bucket := Quick.yy253
theorem iso253 : Span.HOK 12 Fast.src253 dd253 [] := by decide +kernel
theorem smallD253 : Tall.Small dd253 := by
  have a : dd253.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY253 : Tall.Small yy253 := by
  have a : yy253.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan253 : Tall.Proof := (.done [1,2,2,2,2,1,2,2,2,2,1,4,2,2,2,2,1,2,2,1,4,1,8,2,4,2,2,2,2,2,2,4,4,2,2,2,2,1,2,2,2,1,1,1,1,1,4,1,2,8,8,8,4,8,2,1,4,8,2,2,8,1,8,8,8,8,1,2,2,8,4,8,1,3,1,1,2,1,8,1,1,1,2,8,1,8,8,1,1,8,4,4,2,4,4,2,2,4,4,4,4,2,2,2,4,4,12,4,4,4,4,4,4,1,4,1,4,4,4,4,4,4,8,8,8,1,1,16,1,8,2,2,4,4,4,2,1,2,2,1,1,2])
theorem col253 : Tall.check dd253 (yy253.take 142) 5 plan253 := by decide +kernel
theorem blockx253w0 : Blocked dd253 yy253 5 142 := terminal smallY253 (by decide +kernel) (Tall.checkSound smallD253 _ col253)
theorem thin253 : Thin dd253 yy253 5 := finalRows smallY253 blockx253w0
theorem limit253 : Span.Limit 12 5 Fast.src253 := Span.submitDirect iso253 Quick.cover253 thin253
#print axioms limit253
def dd254 : Bucket := Quick.dd254
def yy254 : Bucket := Quick.yy254
theorem iso254 : Span.HOK 12 Fast.src254 dd254 [] := by decide +kernel
theorem smallD254 : Tall.Small dd254 := by
  have a : dd254.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY254 : Tall.Small yy254 := by
  have a : yy254.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan254 : Tall.Proof := (.done [16,16,16,1,8,1,1,2,2,8,1,8,8,8,1,16,1,16,1,16,8,8,16,8,4,4,2,8,4,16,1,1,4,1,1,1,1,1,1,4,12,4,8,4,4,4,4,4,4,16,4,16,16,16,4,2,2,3,1,2,1,1,2,1,1,2,1,3,1,1,2,16,1,1,1,1,1,1,1,1,1,2,16,1,1,2,1,2,1,1,8,16,8,16,16,4,4,8,16,16,4,4,2,2,2,2,2,8,2,2,2,2,1,2,2,8,1,2,2,2,2,2,2,8,2,2,4,1,4,4,4,4,4,8,8,1,1,1,1,1,4,1,1,4,4,2,1,2,1,8,2,2,4,1,16,4,16,4,1,1,8,4,1])
theorem col254 : Tall.check dd254 (yy254.take 163) 5 plan254 := by decide +kernel
theorem blockx254w0 : Blocked dd254 yy254 5 163 := terminal smallY254 (by decide +kernel) (Tall.checkSound smallD254 _ col254)
theorem thin254 : Thin dd254 yy254 5 := finalRows smallY254 blockx254w0
theorem limit254 : Span.Limit 12 5 Fast.src254 := Span.submitDirect iso254 Quick.cover254 thin254
#print axioms limit254
def dd255 : Bucket := Quick.dd255
def yy255 : Bucket := Quick.yy255
theorem iso255 : Span.HOK 12 Fast.src255 dd255 [] := by decide +kernel
theorem smallD255 : Tall.Small dd255 := by
  have a : dd255.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY255 : Tall.Small yy255 := by
  have a : yy255.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan255 : Tall.Proof := (.done [1,1,1,1,1,4,16,4,1,4,4,2,1,8,1,8,2,1,1,16,4,1,4,8,4,4,1,1,1,3,1,1,1,1,1,1,2,2,2,1,1,1,1,1,1,1,1,2,1,1,2,1,2,1,8,2,16,16,2,2,2,2,8,4,1,1,1,1,1,1,1,1,4,4,4,1,1,2,2,4,2,2,1,4,2,4,4,8,2,8,4,2,2,4,1,2,1,1,2,2,2,2,8,2,2,2,2,2,2,6,2,4,4,4,4,2,2,2,4,4,4,8,2,2,1,1,1,1,1,4,1,4,1,1,8,8,1,8,4,8,1,1,1,1,1,8,8,8,8,8,2,8,8,8,2,2,2,2,1,4,8,16])
theorem col255 : Tall.check dd255 (yy255.take 162) 5 plan255 := by decide +kernel
theorem blockx255w0 : Blocked dd255 yy255 5 162 := terminal smallY255 (by decide +kernel) (Tall.checkSound smallD255 _ col255)
theorem thin255 : Thin dd255 yy255 5 := finalRows smallY255 blockx255w0
theorem limit255 : Span.Limit 12 5 Fast.src255 := Span.submitDirect iso255 Quick.cover255 thin255
#print axioms limit255
def dd256 : Bucket := Quick.dd256
def yy256 : Bucket := Quick.yy256
theorem iso256 : Span.HOK 12 Fast.src256 dd256 [] := by decide +kernel
theorem smallD256 : Tall.Small dd256 := by
  have a : dd256.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY256 : Tall.Small yy256 := by
  have a : yy256.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan256 : Tall.Proof := (.done [4,4,4,4,8,1,8,2,2,8,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,3,1,1,1,1,1,3,1,1,2,1,8,1,1,1,1,1,1,2,2,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,4,2,2,2,2,1,4,2,8,2,2,2,1,1,1,1,1,1,1,1,4,4,1,1,1,1,1,2,2,1,1,1,1,1,1,1,1,8,16,8,8,16,8,1,1,1,1,2,2,2,1,1,1,1,8,8,4,4,8,4,4,8,4,4,4,1,1,8,8,16,8,8,16,1,2])
theorem col256 : Tall.check dd256 (yy256.take 139) 5 plan256 := by decide +kernel
theorem blockx256w0 : Blocked dd256 yy256 5 139 := terminal smallY256 (by decide +kernel) (Tall.checkSound smallD256 _ col256)
theorem thin256 : Thin dd256 yy256 5 := finalRows smallY256 blockx256w0
theorem limit256 : Span.Limit 12 5 Fast.src256 := Span.submitDirect iso256 Quick.cover256 thin256
#print axioms limit256
def dd257 : Bucket := Quick.dd257
def yy257 : Bucket := Quick.yy257
theorem iso257 : Span.HOK 12 Fast.src257 dd257 [] := by decide +kernel
theorem smallD257 : Tall.Small dd257 := by
  have a : dd257.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY257 : Tall.Small yy257 := by
  have a : yy257.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan257 : Tall.Proof := (.done [2,3,1,1,1,1,8,1,2,1,1,8,8,2,8,2,8,8,8,8,8,8,16,2,2,2,2,2,8,8,8,2,1,1,1,1,1,1,4,8,4,2,1,1,2,1,1,1,1,8,8,2,1,2,1,2,1,1,1,1,1,8,1,4,1,8,8,4,4,8,4,4,2,2,4,2,4,2,2,2,2,4,2,4,2,1,1,1,1,1,4,1,4,1,4,2,4,1])
theorem col257 : Tall.check dd257 (yy257.take 98) 5 plan257 := by decide +kernel
theorem blockx257w0 : Blocked dd257 yy257 5 98 := terminal smallY257 (by decide +kernel) (Tall.checkSound smallD257 _ col257)
theorem thin257 : Thin dd257 yy257 5 := finalRows smallY257 blockx257w0
theorem limit257 : Span.Limit 12 5 Fast.src257 := Span.submitDirect iso257 Quick.cover257 thin257
#print axioms limit257
def dd258 : Bucket := Quick.dd258
def yy258 : Bucket := Quick.yy258
theorem iso258 : Span.HOK 12 Fast.src258 dd258 [] := by decide +kernel
theorem smallD258 : Tall.Small dd258 := by
  have a : dd258.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY258 : Tall.Small yy258 := by
  have a : yy258.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan258 : Tall.Proof := (.done [2,2,1,8,2,2,2,2,2,2,4,2,1,1,1,1,1,4,8,2,2,1,1,8,4,8,2,2,4,1,1,2,2,1,1,1,1,1,8,2,2,2,2,2,1,1,2,2,2,2,2,2,2,2,2,4,4,4,4,4,2,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,8,8,24,8,8,8,8,8,2,2,8,1,16,8,8,2,1,8,1,1,1,4,4,4,4,4,4,2,6,2,2,2,2,4,4,2,2,4,4,2,4,12,4,4,4,4,4,4,2,2,4,8,4,1,2,1,8,8,2,2,2,2,8,2,2,4,8,4,4,4,8,1,1,8,8,8,2,4,1,1,16,1,8,8,8,2,2,4,8,2,4,1,1,1,1,4,1,4,4,4,1,1,1,1,8,8,1,8,4,4,4])
theorem col258 : Tall.check dd258 (yy258.take 192) 5 plan258 := by decide +kernel
theorem blockx258w0 : Blocked dd258 yy258 5 192 := terminal smallY258 (by decide +kernel) (Tall.checkSound smallD258 _ col258)
theorem thin258 : Thin dd258 yy258 5 := finalRows smallY258 blockx258w0
theorem limit258 : Span.Limit 12 5 Fast.src258 := Span.submitDirect iso258 Quick.cover258 thin258
#print axioms limit258
def dd259 : Bucket := Quick.dd259
def yy259 : Bucket := [219173527,126898327,103952919,40969095,57680775,57746055,219304499,110707091,127418771,127484051,22770179,185877709,152331973,173220549,37045481,104022249,22768649,139478654,138954590,201609966,202654446,139748974,152331886,22300270,139740782,152323694,210015342,212013166,22294062,139759150,22308398,139748910,152331822,26307630,22309934,151802574,202134222,218649294,68993742,210538702,18638414,151807566,22308430,139748942,152331854,22570574,18662990,18670158,210539598,78229582,92887182,93931662,22653454,22751758,14248974,22637582,26831886,13641590,139470710,143665014,139486838,210784950,139487062,173155158,47195110,101987046,109327078,110113510,202658534,177283814,170299750,185865830,22308454,139748966,152331878,126890598,78753894,11611046,15739814,18641606,60306118,119026374,126890694,127406790,77181126,127414470,127414854,7449478,15805318,14264966,15313542,15837830,26833542,127414918,93935750,127477894,22784518,28027398,139740794,21385850,138826362,151409274,151929466,22692474,210505018,205935162,210521146,92493882,210521370,202134250,210571498,18638442,151807594,139748970,152331882,151933546,205935210,11351146,82326634,11375722,210539626,11382890,76394602,78229610,76372138,18705450,26045482,26831914,139748978,22311538,113259490,1929954,110637794,127414882,127414978,138547068,139071324,176819548,139726572,205916908,109321452,202657004,177278188,22294124,22308460,139748972,152331884,22309996,126360780,127405260,210539724,22687308,13643748,127414980,127409348,139071352,127414982,93860550,110637766,126366406,210543302,127410886,22308462,22308458,22570602,5531246,18114158,135554670,21259886,138700398,151283310,22046318,139486830,152069742,22292078,139732590,152315502,22307438,139747950,152330862,202678894,22307950,139748462,152331374,77705326,78749806]
theorem iso259 : Span.HOK 12 Fast.src259 dd259 [] := by decide +kernel
theorem smallD259 : Tall.Small dd259 := by
  have a : dd259.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY259 : Tall.Small yy259 := by
  have a : yy259.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan259 : Tall.Proof := (.done [4,4,4,4,2,4,2,4,4,4,4,2,2,2,2,4,2,1,1,1,1,3,3,1,1,1,1,1,8,1,8,2,2,1,8,1,1,1,1,1,1,1,1,1,1,1,1,2,1,8,1,1,8,8,1,8,1,16,16,16,2,4,16,4,4,4,4,4,1,4,16,16,2,2,2,4,4,4,8,2,8,4,4,4,4,4,4,8,4,8,8,8,8,4,8,4,8,8,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,8,8,8,1,8,8,8,2,2,4,4,4,4,4,2,16,16,16,16,16,1,16,16,2,16,2,2,16,8,16,8,16,4,16,1])
theorem col259 : Tall.check dd259 (yy259.take 156) 5 plan259 := by decide +kernel
theorem blockx259w3 : Blocked dd259 yy259 5 156 := terminal smallY259 (by decide +kernel) (Tall.checkSound smallD259 _ col259)
def pool259 : ℕ := 0x96340dc4a1b06e48a3237215191b82a8c8dcc14a26e48a3137215189b82a8c4dc914266e42a1337055099b9220ccdc850666e0a83337241199b9088ccdc144666e40a3337045199b80a8ccdc158666a0aa3335055199b8f30458cc8ca2c63c419631a60cb18b30658c79832c642507bc1e607310f3065880d02fe40ad172632325330f3019987881ccc0aa3636245199b10a8ccd8154666c0aa17362a4433b182899d86841cec623057621503bb15141ab884a0f5c42107be1e60cb08f3064c469832e200eb9711b00cf882a8e4e485466720ccb6150635b0a823ad85448d58aa254d8351236c1a815b60d4c8c946a056ca3513a0d1a815a68d4c46526a4872935245199a90a8ccd490c666a08e3335323443a9818a5d4c8c4d1a2c1ac1d323130e988ca474c8c0d3a0ad213d243909e920ca4f4846527a0a3293d215119e8357540c15baa063cc944316656218f30650c1997286078d54303a6aa181b3550c0f12b86038d5c31e60c918f30618c499b0c63cc09631e40cb18e30658c39832c608e396303c0ae98162574c4b1b0663c81933245199990a8cccc154666658a0b33289a459952245ccc1452e634819731a10cb98c2865cc2d023e652911ab21419d59920a56c850667644813bb21409dd81a04eec1996c0e0acb6070365b0382b6541c159aa0e2cca44716256238953609cc8c944e08e7127047319382b0cc9c914664e42a332705519939218cc9c11c664e646486710730b39a10a59cc0c52ce48629670551b0b8322d85c914662e42a3317055198b90a91c5c1542e2e6518837321251b92288cdc854466e0aa2337245199b90a8ccdcc1442ee602297721211d790a08cfc15b6c09319a07488d513a54a6458a91466c558a2266856dc80cf328126798419334ca0c9b44948cc6e2450e370238713891c398c8c85cf20a12ed105297
def bias259 : ℕ := 0x1ffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffff9ffffffefffffff7ffffffbffffffdffffffeffffffe7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffff9ffffffcfffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff7ffffffbffffffdffffffefffffff
theorem shaped259 : pool259 = values yy259 := by decide +kernel
theorem total259 : bias259 = high yy259 := by decide +kernel
theorem count259 : 186=yy259.length := by decide +kernel
def chartx259w2 : Bins := [labels 6 0x9300890046000f000e000b,labels 15 0x9b007f007e007d006b0069002200210020001f001e001c0010000a0006,labels 1 0x1d]
theorem inspectx259w2 : compactInspect dd259 pool259 bias259 186 76030662 162 2 156 5 chartx259w2 := by decide +kernel
theorem blockx259w2 : Blocked dd259 yy259 5 162 := singleStep smallD259 smallY259 shaped259 total259 count259 inspectx259w2 blockx259w3
def chartx259w1 : Bins := [labels 5 0x5e005a004600020001,labels 5 0x960089000900080007]
theorem inspectx259w1 : compactInspect dd259 pool259 bias259 186 22046314 165 2 162 5 chartx259w1 := by decide +kernel
theorem blockx259w1 : Blocked dd259 yy259 5 165 := singleStep smallD259 smallY259 shaped259 total259 count259 inspectx259w1 blockx259w2
def chartx259w0 : Bins := [labels 22 0x9900610060005f0056005400a000530052009f009e009c00500047003f0009000800060005000300020000,labels 21 0x9a0086005e005d005b005a005900580057005500a10051009d009c004f003300320010000a00070004,labels 13 0x9b0097009600950094008c008b008a008900880087006c003e,labels 12 0x8e008d005c00460044003d000f000e000d000c000b0001]
theorem inspectx259w0 : compactInspect dd259 pool259 bias259 186 8302 186 1 165 5 chartx259w0 := by decide +kernel
theorem blockx259w0 : Blocked dd259 yy259 5 186 := singleStep smallD259 smallY259 shaped259 total259 count259 inspectx259w0 blockx259w1
theorem thin259 : Thin dd259 yy259 5 := finalRows smallY259 blockx259w0
def omit259 : Bucket := []
def perm259 : Bucket := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,165,162,21,166,22,167,168,169,170,171,172,173,174,175,176,23,24,25,177,178,179,180,26,181,182,183,184,27,185,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,156,157,158,81,159,82,83,160,161,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,163,113,114,164,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155]
theorem choice259 : Span.exactList Quick.yy259 omit259 yy259 perm259 := by decide +kernel
theorem limit259 : Span.Limit 12 5 Fast.src259 := by
  apply Span.submit iso259 Quick.cover259 smallY259 choice259 thin259
  simp [omit259]
#print axioms limit259
def dd260 : Bucket := Quick.dd260
def yy260 : Bucket := Quick.yy260
theorem iso260 : Span.HOK 12 Fast.src260 dd260 [] := by decide +kernel
theorem smallD260 : Tall.Small dd260 := by
  have a : dd260.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
theorem smallY260 : Tall.Small yy260 := by
  have a : yy260.all (fun y => decide (y<Quick.b)) := by decide +kernel
  exact fun _ m => of_decide_eq_true (List.all_eq_true.mp a _ m)
def plan260 : Tall.Proof := (.done [8,8,8,16,8,8,8,16,8,8,4,16,4,16,8,16,4,4,4,16,8,16,2,8,8,16,4,4,8,4,4,1,1,2,1,1,3,3,1,3,1,1,1,1,2,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,2,2,10,2,2,2,2,2,2,2,8,8,8,16,8,8,1,1,1,1,1,1,1,1,1,1,1,8,8,8,8,8,1,1,1,1,1,8,1,1,1,1,8,8,8,1,17,1,1,1,1,1,16,1,16,8,2,2,2,2,8,1,1,1,1,1,1,2,1,1,1,2,1,8,4,4,8,8,8,1,1,1,16,4,8,8,4,6,2,16,4,2,2,2,2,2,16,4,2,4,4,1,8,16,1,8,8,1,2,1,16,8,2,2,8,16,8,16,16,4,16,4,4,16,4,4,4,8,8,4,4,4,16,4,4,4,4,4,4,16,1,8,4,4,4,16,2,2,2,2,4,2,8,4,4,4,16,1,16,4,1,2,2,2,2,1,2,2,2,1,2,2,2,1,1,2,1,2,2,2,2,2,2,2,2,8,1,1,1,1,1,2,8,2,2,1,2,1,8,4,2,2,2,2,1,4,8,8,1,1,1,1,8,1,1,1,1,1,8,8,1,1,1,1,8,1,8,16,1,1,16,16,1])
theorem col260 : Tall.check dd260 (yy260.take 299) 5 plan260 := by decide +kernel
theorem blockx260w0 : Blocked dd260 yy260 5 299 := terminal smallY260 (by decide +kernel) (Tall.checkSound smallD260 _ col260)
theorem thin260 : Thin dd260 yy260 5 := finalRows smallY260 blockx260w0
theorem limit260 : Span.Limit 12 5 Fast.src260 := Span.submitDirect iso260 Quick.cover260 thin260
#print axioms limit260
end Ribbon
