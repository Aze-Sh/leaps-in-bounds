import Cut28x442v226
import Cut28x443v230
import Cut28x443v233
import Cut28x444v238
import Cut28x444v246
import Cut28x445v251
import Cut28x445v256
import Cut28x446v271
import Cut28x446v277
import Cut28x447v296
import Cut28x447v301
import Cut28x447v303
import Cut28x448v308
import Cut28x448v314
import Cut28x449v319
import Cut28x449v386
import Index119x31
import BookRule28
namespace Mark28
set_option maxHeartbeats 9900000
set_option maxRecDepth 34000
theorem carried226 : Clear (page leaf226) := provePage listed226 solved226 (by decide +kernel)
theorem carried227 : Clear (page leaf227) := provePage listed227 solved227 (by decide +kernel)
theorem carried228 : Clear (page leaf228) := provePage listed228 solved228 (by decide +kernel)
theorem clearPage496 : Clear dbPage496 := (zipClear carried226 (zipClear carried227 carried228))
theorem carried230 : Clear (page leaf230) := provePage listed230 solved230 (by decide +kernel)
theorem carried231 : Clear (page leaf231) := provePage listed231 solved231 (by decide +kernel)
theorem carried232 : Clear (page leaf232) := provePage listed232 solved232 (by decide +kernel)
theorem clearPage497 : Clear dbPage497 := (zipClear carried230 (zipClear carried231 carried232))
theorem carried233 : Clear (page leaf233) := provePage listed233 solved233 (by decide +kernel)
theorem carried236 : Clear (page leaf236) := provePage listed236 solved236 (by decide +kernel)
theorem clearPage498 : Clear dbPage498 := (zipClear carried233 carried236)
theorem carried238 : Clear (page leaf238) := provePage listed238 solved238 (by decide +kernel)
theorem carried242 : Clear (page leaf242) := provePage listed242 solved242 (by decide +kernel)
theorem carried244 : Clear (page leaf244) := provePage listed244 solved244 (by decide +kernel)
theorem carried245 : Clear (page leaf245) := provePage listed245 solved245 (by decide +kernel)
theorem clearPage499 : Clear dbPage499 := (zipClear (zipClear carried238 carried242) (zipClear carried244 carried245))
theorem carried246 : Clear (page leaf246) := provePage listed246 solved246 (by decide +kernel)
theorem clearPage500 : Clear dbPage500 := carried246
theorem carried251 : Clear (page leaf251) := provePage listed251 solved251 (by decide +kernel)
theorem carried253 : Clear (page leaf253) := provePage listed253 solved253 (by decide +kernel)
theorem carried254 : Clear (page leaf254) := provePage listed254 solved254 (by decide +kernel)
theorem clearPage501 : Clear dbPage501 := (zipClear carried251 (zipClear carried253 carried254))
theorem carried256 : Clear (page leaf256) := provePage listed256 solved256 (by decide +kernel)
theorem carried259 : Clear (page leaf259) := provePage listed259 solved259 (by decide +kernel)
theorem clearPage502 : Clear dbPage502 := (zipClear carried256 carried259)
theorem carried271 : Clear (page leaf271) := provePage listed271 solved271 (by decide +kernel)
theorem carried274 : Clear (page leaf274) := provePage listed274 solved274 (by decide +kernel)
theorem carried275 : Clear (page leaf275) := provePage listed275 solved275 (by decide +kernel)
theorem clearPage503 : Clear dbPage503 := (zipClear carried271 (zipClear carried274 carried275))
theorem carried277 : Clear (page leaf277) := provePage listed277 solved277 (by decide +kernel)
theorem carried293 : Clear (page leaf293) := provePage listed293 solved293 (by decide +kernel)
theorem clearPage504 : Clear dbPage504 := (zipClear carried277 carried293)
theorem carried296 : Clear (page leaf296) := provePage listed296 solved296 (by decide +kernel)
theorem carried297 : Clear (page leaf297) := provePage listed297 solved297 (by decide +kernel)
theorem clearPage505 : Clear dbPage505 := (zipClear carried296 carried297)
theorem carried301 : Clear (page leaf301) := provePage listed301 solved301 (by decide +kernel)
theorem clearPage506 : Clear dbPage506 := carried301
theorem carried303 : Clear (page leaf303) := provePage listed303 solved303 (by decide +kernel)
theorem carried306 : Clear (page leaf306) := provePage listed306 solved306 (by decide +kernel)
theorem clearPage507 : Clear dbPage507 := (zipClear carried303 carried306)
theorem carried308 : Clear (page leaf308) := provePage listed308 solved308 (by decide +kernel)
theorem carried311 : Clear (page leaf311) := provePage listed311 solved311 (by decide +kernel)
theorem carried312 : Clear (page leaf312) := provePage listed312 solved312 (by decide +kernel)
theorem clearPage508 : Clear dbPage508 := (zipClear carried308 (zipClear carried311 carried312))
theorem carried314 : Clear (page leaf314) := provePage listed314 solved314 (by decide +kernel)
theorem carried316 : Clear (page leaf316) := provePage listed316 solved316 (by decide +kernel)
theorem clearPage509 : Clear dbPage509 := (zipClear carried314 carried316)
theorem carried319 : Clear (page leaf319) := provePage listed319 solved319 (by decide +kernel)
theorem carried322 : Clear (page leaf322) := provePage listed322 solved322 (by decide +kernel)
theorem carried336 : Clear (page leaf336) := provePage listed336 solved336 (by decide +kernel)
theorem carried339 : Clear (page leaf339) := provePage listed339 solved339 (by decide +kernel)
theorem clearPage510 : Clear dbPage510 := (zipClear (zipClear carried319 carried322) (zipClear carried336 carried339))
theorem carried386 : Clear (page leaf386) := provePage listed386 solved386 (by decide +kernel)
theorem clearPage511 : Clear dbPage511 := carried386
theorem clearChapter31 : Clear dbChapter31 := (zipClear (zipClear (zipClear (zipClear clearPage496 clearPage497) (zipClear clearPage498 clearPage499)) (zipClear (zipClear clearPage500 clearPage501) (zipClear clearPage502 clearPage503))) (zipClear (zipClear (zipClear clearPage504 clearPage505) (zipClear clearPage506 clearPage507)) (zipClear (zipClear clearPage508 clearPage509) (zipClear clearPage510 clearPage511))))
#print axioms clearChapter31
end Mark28
