import Cut28x459v818
import Cut28x459v830
import Cut28x460v832
import Cut28x460v835
import Cut28x461v838
import Cut28x462v857
import Cut28x462v875
import Cut28x463v878
import Cut28x464v904
import Cut28x464v914
import Cut28x465v916
import Cut28x465v931
import Cut28x466v936
import Cut28x466v940
import Cut28x467v951
import Cut28x467v956
import Index119x33
import BookRule28
namespace Mark28
set_option maxHeartbeats 9900000
set_option maxRecDepth 34000
theorem carried818 : Clear (page leaf818) := provePage listed818 solved818 (by decide +kernel)
theorem carried825 : Clear (page leaf825) := provePage listed825 solved825 (by decide +kernel)
theorem carried826 : Clear (page leaf826) := provePage listed826 solved826 (by decide +kernel)
theorem carried827 : Clear (page leaf827) := provePage listed827 solved827 (by decide +kernel)
theorem clearPage528 : Clear dbPage528 := (zipClear (zipClear carried818 carried825) (zipClear carried826 carried827))
theorem carried830 : Clear (page leaf830) := provePage listed830 solved830 (by decide +kernel)
theorem clearPage529 : Clear dbPage529 := carried830
theorem carried832 : Clear (page leaf832) := provePage listed832 solved832 (by decide +kernel)
theorem carried833 : Clear (page leaf833) := provePage listed833 solved833 (by decide +kernel)
theorem carried834 : Clear (page leaf834) := provePage listed834 solved834 (by decide +kernel)
theorem clearPage530 : Clear dbPage530 := (zipClear carried832 (zipClear carried833 carried834))
theorem carried835 : Clear (page leaf835) := provePage listed835 solved835 (by decide +kernel)
theorem carried836 : Clear (page leaf836) := provePage listed836 solved836 (by decide +kernel)
theorem clearPage531 : Clear dbPage531 := (zipClear carried835 carried836)
theorem carried838 : Clear (page leaf838) := provePage listed838 solved838 (by decide +kernel)
theorem carried841 : Clear (page leaf841) := provePage listed841 solved841 (by decide +kernel)
theorem carried847 : Clear (page leaf847) := provePage listed847 solved847 (by decide +kernel)
theorem carried852 : Clear (page leaf852) := provePage listed852 solved852 (by decide +kernel)
theorem carried856 : Clear (page leaf856) := provePage listed856 solved856 (by decide +kernel)
theorem clearPage532 : Clear dbPage532 := (zipClear (zipClear carried838 carried841) (zipClear carried847 (zipClear carried852 carried856)))
theorem carried857 : Clear (page leaf857) := provePage listed857 solved857 (by decide +kernel)
theorem carried868 : Clear (page leaf868) := provePage listed868 solved868 (by decide +kernel)
theorem carried871 : Clear (page leaf871) := provePage listed871 solved871 (by decide +kernel)
theorem clearPage533 : Clear dbPage533 := (zipClear carried857 (zipClear carried868 carried871))
theorem carried875 : Clear (page leaf875) := provePage listed875 solved875 (by decide +kernel)
theorem carried877 : Clear (page leaf877) := provePage listed877 solved877 (by decide +kernel)
theorem clearPage534 : Clear dbPage534 := (zipClear carried875 carried877)
theorem carried878 : Clear (page leaf878) := provePage listed878 solved878 (by decide +kernel)
theorem carried885 : Clear (page leaf885) := provePage listed885 solved885 (by decide +kernel)
theorem carried895 : Clear (page leaf895) := provePage listed895 solved895 (by decide +kernel)
theorem carried896 : Clear (page leaf896) := provePage listed896 solved896 (by decide +kernel)
theorem carried903 : Clear (page leaf903) := provePage listed903 solved903 (by decide +kernel)
theorem clearPage535 : Clear dbPage535 := (zipClear (zipClear carried878 carried885) (zipClear carried895 (zipClear carried896 carried903)))
theorem carried904 : Clear (page leaf904) := provePage listed904 solved904 (by decide +kernel)
theorem carried907 : Clear (page leaf907) := provePage listed907 solved907 (by decide +kernel)
theorem carried908 : Clear (page leaf908) := provePage listed908 solved908 (by decide +kernel)
theorem carried911 : Clear (page leaf911) := provePage listed911 solved911 (by decide +kernel)
theorem clearPage536 : Clear dbPage536 := (zipClear (zipClear carried904 carried907) (zipClear carried908 carried911))
theorem carried914 : Clear (page leaf914) := provePage listed914 solved914 (by decide +kernel)
theorem clearPage537 : Clear dbPage537 := carried914
theorem carried916 : Clear (page leaf916) := provePage listed916 solved916 (by decide +kernel)
theorem carried921 : Clear (page leaf921) := provePage listed921 solved921 (by decide +kernel)
theorem carried922 : Clear (page leaf922) := provePage listed922 solved922 (by decide +kernel)
theorem clearPage538 : Clear dbPage538 := (zipClear carried916 (zipClear carried921 carried922))
theorem carried931 : Clear (page leaf931) := provePage listed931 solved931 (by decide +kernel)
theorem carried933 : Clear (page leaf933) := provePage listed933 solved933 (by decide +kernel)
theorem clearPage539 : Clear dbPage539 := (zipClear carried931 carried933)
theorem carried936 : Clear (page leaf936) := provePage listed936 solved936 (by decide +kernel)
theorem carried937 : Clear (page leaf937) := provePage listed937 solved937 (by decide +kernel)
theorem carried938 : Clear (page leaf938) := provePage listed938 solved938 (by decide +kernel)
theorem clearPage540 : Clear dbPage540 := (zipClear carried936 (zipClear carried937 carried938))
theorem carried940 : Clear (page leaf940) := provePage listed940 solved940 (by decide +kernel)
theorem carried944 : Clear (page leaf944) := provePage listed944 solved944 (by decide +kernel)
theorem clearPage541 : Clear dbPage541 := (zipClear carried940 carried944)
theorem carried951 : Clear (page leaf951) := provePage listed951 solved951 (by decide +kernel)
theorem carried953 : Clear (page leaf953) := provePage listed953 solved953 (by decide +kernel)
theorem carried954 : Clear (page leaf954) := provePage listed954 solved954 (by decide +kernel)
theorem carried955 : Clear (page leaf955) := provePage listed955 solved955 (by decide +kernel)
theorem clearPage542 : Clear dbPage542 := (zipClear (zipClear carried951 carried953) (zipClear carried954 carried955))
theorem carried956 : Clear (page leaf956) := provePage listed956 solved956 (by decide +kernel)
theorem clearPage543 : Clear dbPage543 := carried956
theorem clearChapter33 : Clear dbChapter33 := (zipClear (zipClear (zipClear (zipClear clearPage528 clearPage529) (zipClear clearPage530 clearPage531)) (zipClear (zipClear clearPage532 clearPage533) (zipClear clearPage534 clearPage535))) (zipClear (zipClear (zipClear clearPage536 clearPage537) (zipClear clearPage538 clearPage539)) (zipClear (zipClear clearPage540 clearPage541) (zipClear clearPage542 clearPage543))))
#print axioms clearChapter33
end Mark28
