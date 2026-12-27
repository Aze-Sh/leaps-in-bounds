import AllStars
import Move28
namespace Pass28
open F5 Fast
set_option maxRecDepth 64000
set_option maxHeartbeats 100000000
structure Cases : Prop where
  jobTen : ∀ v ∈ Anchor.sets11, Move 10 4 16 27 v G28.ten
  jobNext5 : ∀ v ∈ F5.seeds11, Move 11 5 1 6 v G28.level6
  jobNext6 : ∀ v ∈ G28.level6, Move 11 5 1 7 v G28.level7
  jobNext7 : ∀ v ∈ G28.level7, Move 11 5 1 8 v G28.level8
  jobNext8 : ∀ v ∈ G28.level8, Move 11 5 1 9 v G28.level9
  jobNext9 : ∀ v ∈ G28.level9, Move 11 5 1 10 v G28.level10
  jobNext10 : ∀ v ∈ G28.level10, Move 11 5 1 11 v G28.level11
  jobBan7 : ∀ v ∈ G28.level7, Move 11 4 18 18 v []
  jobBan8 : ∀ v ∈ G28.level8, Move 11 4 16 16 v []
  jobBan9 : ∀ v ∈ G28.level9, Move 11 4 14 14 v []
  jobBan10 : ∀ v ∈ G28.level10, Move 11 4 12 12 v []
  jobBan11 : ∀ v ∈ G28.level11, Move 11 4 10 10 v []
  jobFive : ∀ v ∈ F5.seeds11, Move 11 4 22 22 v G28.union11
  jobSix : ∀ v ∈ G28.level6, Move 11 4 20 20 v G28.lines6
  jobNoOne : ∀ v ∈ G28.lines6, Move 11 4 1 21 v []
  jobTriple : ∀ v ∈ G28.lines6, Move 11 3 1 1 v G28.union11
end Pass28
