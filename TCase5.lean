import TabMerge
namespace F5
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000
theorem part5_0_64 : rowSet d5 g5 0 64 := by decide +kernel
theorem part5_64_64 : rowSet d5 g5 64 64 := by decide +kernel
theorem part5_0_128 : rowSet d5 g5 0 128 := splitTest (a:=64) (b:=64) part5_0_64 part5_64_64
theorem part5_128_64 : rowSet d5 g5 128 64 := by decide +kernel
theorem part5_192_64 : rowSet d5 g5 192 64 := by decide +kernel
theorem part5_128_128 : rowSet d5 g5 128 128 := splitTest (a:=64) (b:=64) part5_128_64 part5_192_64
theorem part5_0_256 : rowSet d5 g5 0 256 := splitTest (a:=128) (b:=128) part5_0_128 part5_128_128
theorem part5_256_64 : rowSet d5 g5 256 64 := by decide +kernel
theorem part5_320_64 : rowSet d5 g5 320 64 := by decide +kernel
theorem part5_256_128 : rowSet d5 g5 256 128 := splitTest (a:=64) (b:=64) part5_256_64 part5_320_64
theorem part5_384_64 : rowSet d5 g5 384 64 := by decide +kernel
theorem part5_448_64 : rowSet d5 g5 448 64 := by decide +kernel
theorem part5_384_128 : rowSet d5 g5 384 128 := splitTest (a:=64) (b:=64) part5_384_64 part5_448_64
theorem part5_256_256 : rowSet d5 g5 256 256 := splitTest (a:=128) (b:=128) part5_256_128 part5_384_128
theorem part5_0_512 : rowSet d5 g5 0 512 := splitTest (a:=256) (b:=256) part5_0_256 part5_256_256
theorem part5_512_64 : rowSet d5 g5 512 64 := by decide +kernel
theorem part5_576_64 : rowSet d5 g5 576 64 := by decide +kernel
theorem part5_512_128 : rowSet d5 g5 512 128 := splitTest (a:=64) (b:=64) part5_512_64 part5_576_64
theorem part5_640_64 : rowSet d5 g5 640 64 := by decide +kernel
theorem part5_704_64 : rowSet d5 g5 704 64 := by decide +kernel
theorem part5_640_128 : rowSet d5 g5 640 128 := splitTest (a:=64) (b:=64) part5_640_64 part5_704_64
theorem part5_512_256 : rowSet d5 g5 512 256 := splitTest (a:=128) (b:=128) part5_512_128 part5_640_128
theorem part5_768_64 : rowSet d5 g5 768 64 := by decide +kernel
theorem part5_832_64 : rowSet d5 g5 832 64 := by decide +kernel
theorem part5_768_128 : rowSet d5 g5 768 128 := splitTest (a:=64) (b:=64) part5_768_64 part5_832_64
theorem part5_896_64 : rowSet d5 g5 896 64 := by decide +kernel
theorem part5_960_64 : rowSet d5 g5 960 64 := by decide +kernel
theorem part5_896_128 : rowSet d5 g5 896 128 := splitTest (a:=64) (b:=64) part5_896_64 part5_960_64
theorem part5_768_256 : rowSet d5 g5 768 256 := splitTest (a:=128) (b:=128) part5_768_128 part5_896_128
theorem part5_512_512 : rowSet d5 g5 512 512 := splitTest (a:=256) (b:=256) part5_512_256 part5_768_256
theorem part5_0_1024 : rowSet d5 g5 0 1024 := splitTest (a:=512) (b:=512) part5_0_512 part5_512_512
theorem part5_1024_64 : rowSet d5 g5 1024 64 := by decide +kernel
theorem part5_1088_64 : rowSet d5 g5 1088 64 := by decide +kernel
theorem part5_1024_128 : rowSet d5 g5 1024 128 := splitTest (a:=64) (b:=64) part5_1024_64 part5_1088_64
theorem part5_1152_64 : rowSet d5 g5 1152 64 := by decide +kernel
theorem part5_1216_64 : rowSet d5 g5 1216 64 := by decide +kernel
theorem part5_1152_128 : rowSet d5 g5 1152 128 := splitTest (a:=64) (b:=64) part5_1152_64 part5_1216_64
theorem part5_1024_256 : rowSet d5 g5 1024 256 := splitTest (a:=128) (b:=128) part5_1024_128 part5_1152_128
theorem part5_1280_64 : rowSet d5 g5 1280 64 := by decide +kernel
theorem part5_1344_64 : rowSet d5 g5 1344 64 := by decide +kernel
theorem part5_1280_128 : rowSet d5 g5 1280 128 := splitTest (a:=64) (b:=64) part5_1280_64 part5_1344_64
theorem part5_1408_64 : rowSet d5 g5 1408 64 := by decide +kernel
theorem part5_1472_64 : rowSet d5 g5 1472 64 := by decide +kernel
theorem part5_1408_128 : rowSet d5 g5 1408 128 := splitTest (a:=64) (b:=64) part5_1408_64 part5_1472_64
theorem part5_1280_256 : rowSet d5 g5 1280 256 := splitTest (a:=128) (b:=128) part5_1280_128 part5_1408_128
theorem part5_1024_512 : rowSet d5 g5 1024 512 := splitTest (a:=256) (b:=256) part5_1024_256 part5_1280_256
theorem part5_1536_64 : rowSet d5 g5 1536 64 := by decide +kernel
theorem part5_1600_64 : rowSet d5 g5 1600 64 := by decide +kernel
theorem part5_1536_128 : rowSet d5 g5 1536 128 := splitTest (a:=64) (b:=64) part5_1536_64 part5_1600_64
theorem part5_1664_64 : rowSet d5 g5 1664 64 := by decide +kernel
theorem part5_1728_64 : rowSet d5 g5 1728 64 := by decide +kernel
theorem part5_1664_128 : rowSet d5 g5 1664 128 := splitTest (a:=64) (b:=64) part5_1664_64 part5_1728_64
theorem part5_1536_256 : rowSet d5 g5 1536 256 := splitTest (a:=128) (b:=128) part5_1536_128 part5_1664_128
theorem part5_1792_64 : rowSet d5 g5 1792 64 := by decide +kernel
theorem part5_1856_64 : rowSet d5 g5 1856 64 := by decide +kernel
theorem part5_1792_128 : rowSet d5 g5 1792 128 := splitTest (a:=64) (b:=64) part5_1792_64 part5_1856_64
theorem part5_1920_64 : rowSet d5 g5 1920 64 := by decide +kernel
theorem part5_1984_64 : rowSet d5 g5 1984 64 := by decide +kernel
theorem part5_1920_128 : rowSet d5 g5 1920 128 := splitTest (a:=64) (b:=64) part5_1920_64 part5_1984_64
theorem part5_1792_256 : rowSet d5 g5 1792 256 := splitTest (a:=128) (b:=128) part5_1792_128 part5_1920_128
theorem part5_1536_512 : rowSet d5 g5 1536 512 := splitTest (a:=256) (b:=256) part5_1536_256 part5_1792_256
theorem part5_1024_1024 : rowSet d5 g5 1024 1024 := splitTest (a:=512) (b:=512) part5_1024_512 part5_1536_512
theorem part5_0_2048 : rowSet d5 g5 0 2048 := splitTest (a:=1024) (b:=1024) part5_0_1024 part5_1024_1024
end F5
