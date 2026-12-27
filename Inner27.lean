import Expand27
import List27
import Terms28
namespace Rated
structure Paths : Prop where
  haveTen : ∀ v ∈ Anchor.sets11, Pass28.Move 10 4 15 26 v G27.ten
  haveTwelve : ∀ v ∈ F5.base12, Pass28.Move 12 4 14 14 v G27.twelve
  haveSixBig : ∀ v ∈ Fast.withTen, Pass28.Move 12 4 15 15 v G27.twelve
  haveBan8 : ∀ v ∈ G28.level8, Pass28.Move 11 4 15 15 v []
  haveBan9 : ∀ v ∈ G28.level9, Pass28.Move 11 4 13 13 v []
  haveBan10 : ∀ v ∈ G28.level10, Pass28.Move 11 4 11 11 v []
  haveBan11 : ∀ v ∈ G28.level11, Pass28.Move 11 4 9 9 v []
  haveFull : ∀ v ∈ G28.level6, Pass28.Move 11 4 20 20 v G27.full
  haveSeven : ∀ v ∈ G28.level7, Pass28.Move 11 4 17 17 v G27.seven
  haveTwo : ∀ v ∈ G27.seven, Pass28.Move 11 3 2 2 v G27.eleven
  haveStar1 : ∀ v ∈ G27.seed, Pass28.Move 11 5 1 1 v G27.marked1
  haveStar2 : ∀ v ∈ G27.marked1, Pass28.Move 11 5 1 2 v G27.marked2
  haveStar3 : ∀ v ∈ G27.marked2, Pass28.Move 11 5 1 3 v G27.marked3
  haveFinalStar : ∀ v ∈ G27.marked3, Pass28.Move 11 4 21 22 v G27.eleven
  haveSix : ∀ v ∈ G28.level6, Pass28.Move 11 4 19 19 v G27.six
  haveThree : ∀ v ∈ G27.six, Pass28.Move 11 3 1 1 v G27.eleven
  haveFive : ∀ v ∈ F5.seeds11, Pass28.Move 11 4 21 21 v G27.eleven
end Rated
