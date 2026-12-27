import TabMerge
namespace F5
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000
theorem part4_0_64 : rowSet d4 g4 0 64 := by decide +kernel
theorem part4_64_64 : rowSet d4 g4 64 64 := by decide +kernel
theorem part4_0_128 : rowSet d4 g4 0 128 := splitTest (a:=64) (b:=64) part4_0_64 part4_64_64
theorem part4_128_64 : rowSet d4 g4 128 64 := by decide +kernel
theorem part4_192_64 : rowSet d4 g4 192 64 := by decide +kernel
theorem part4_128_128 : rowSet d4 g4 128 128 := splitTest (a:=64) (b:=64) part4_128_64 part4_192_64
theorem part4_0_256 : rowSet d4 g4 0 256 := splitTest (a:=128) (b:=128) part4_0_128 part4_128_128
theorem part4_256_64 : rowSet d4 g4 256 64 := by decide +kernel
theorem part4_320_64 : rowSet d4 g4 320 64 := by decide +kernel
theorem part4_256_128 : rowSet d4 g4 256 128 := splitTest (a:=64) (b:=64) part4_256_64 part4_320_64
theorem part4_384_64 : rowSet d4 g4 384 64 := by decide +kernel
theorem part4_448_64 : rowSet d4 g4 448 64 := by decide +kernel
theorem part4_384_128 : rowSet d4 g4 384 128 := splitTest (a:=64) (b:=64) part4_384_64 part4_448_64
theorem part4_256_256 : rowSet d4 g4 256 256 := splitTest (a:=128) (b:=128) part4_256_128 part4_384_128
theorem part4_0_512 : rowSet d4 g4 0 512 := splitTest (a:=256) (b:=256) part4_0_256 part4_256_256
theorem part4_512_64 : rowSet d4 g4 512 64 := by decide +kernel
theorem part4_576_64 : rowSet d4 g4 576 64 := by decide +kernel
theorem part4_512_128 : rowSet d4 g4 512 128 := splitTest (a:=64) (b:=64) part4_512_64 part4_576_64
theorem part4_640_64 : rowSet d4 g4 640 64 := by decide +kernel
theorem part4_704_64 : rowSet d4 g4 704 64 := by decide +kernel
theorem part4_640_128 : rowSet d4 g4 640 128 := splitTest (a:=64) (b:=64) part4_640_64 part4_704_64
theorem part4_512_256 : rowSet d4 g4 512 256 := splitTest (a:=128) (b:=128) part4_512_128 part4_640_128
theorem part4_768_64 : rowSet d4 g4 768 64 := by decide +kernel
theorem part4_832_64 : rowSet d4 g4 832 64 := by decide +kernel
theorem part4_768_128 : rowSet d4 g4 768 128 := splitTest (a:=64) (b:=64) part4_768_64 part4_832_64
theorem part4_896_64 : rowSet d4 g4 896 64 := by decide +kernel
theorem part4_960_64 : rowSet d4 g4 960 64 := by decide +kernel
theorem part4_896_128 : rowSet d4 g4 896 128 := splitTest (a:=64) (b:=64) part4_896_64 part4_960_64
theorem part4_768_256 : rowSet d4 g4 768 256 := splitTest (a:=128) (b:=128) part4_768_128 part4_896_128
theorem part4_512_512 : rowSet d4 g4 512 512 := splitTest (a:=256) (b:=256) part4_512_256 part4_768_256
theorem part4_0_1024 : rowSet d4 g4 0 1024 := splitTest (a:=512) (b:=512) part4_0_512 part4_512_512
theorem part4_1024_64 : rowSet d4 g4 1024 64 := by decide +kernel
theorem part4_1088_64 : rowSet d4 g4 1088 64 := by decide +kernel
theorem part4_1024_128 : rowSet d4 g4 1024 128 := splitTest (a:=64) (b:=64) part4_1024_64 part4_1088_64
theorem part4_1152_64 : rowSet d4 g4 1152 64 := by decide +kernel
theorem part4_1216_64 : rowSet d4 g4 1216 64 := by decide +kernel
theorem part4_1152_128 : rowSet d4 g4 1152 128 := splitTest (a:=64) (b:=64) part4_1152_64 part4_1216_64
theorem part4_1024_256 : rowSet d4 g4 1024 256 := splitTest (a:=128) (b:=128) part4_1024_128 part4_1152_128
theorem part4_1280_64 : rowSet d4 g4 1280 64 := by decide +kernel
theorem part4_1344_64 : rowSet d4 g4 1344 64 := by decide +kernel
theorem part4_1280_128 : rowSet d4 g4 1280 128 := splitTest (a:=64) (b:=64) part4_1280_64 part4_1344_64
theorem part4_1408_64 : rowSet d4 g4 1408 64 := by decide +kernel
theorem part4_1472_64 : rowSet d4 g4 1472 64 := by decide +kernel
theorem part4_1408_128 : rowSet d4 g4 1408 128 := splitTest (a:=64) (b:=64) part4_1408_64 part4_1472_64
theorem part4_1280_256 : rowSet d4 g4 1280 256 := splitTest (a:=128) (b:=128) part4_1280_128 part4_1408_128
theorem part4_1024_512 : rowSet d4 g4 1024 512 := splitTest (a:=256) (b:=256) part4_1024_256 part4_1280_256
theorem part4_1536_64 : rowSet d4 g4 1536 64 := by decide +kernel
theorem part4_1600_64 : rowSet d4 g4 1600 64 := by decide +kernel
theorem part4_1536_128 : rowSet d4 g4 1536 128 := splitTest (a:=64) (b:=64) part4_1536_64 part4_1600_64
theorem part4_1664_64 : rowSet d4 g4 1664 64 := by decide +kernel
theorem part4_1728_64 : rowSet d4 g4 1728 64 := by decide +kernel
theorem part4_1664_128 : rowSet d4 g4 1664 128 := splitTest (a:=64) (b:=64) part4_1664_64 part4_1728_64
theorem part4_1536_256 : rowSet d4 g4 1536 256 := splitTest (a:=128) (b:=128) part4_1536_128 part4_1664_128
theorem part4_1792_64 : rowSet d4 g4 1792 64 := by decide +kernel
theorem part4_1856_64 : rowSet d4 g4 1856 64 := by decide +kernel
theorem part4_1792_128 : rowSet d4 g4 1792 128 := splitTest (a:=64) (b:=64) part4_1792_64 part4_1856_64
theorem part4_1920_64 : rowSet d4 g4 1920 64 := by decide +kernel
theorem part4_1984_64 : rowSet d4 g4 1984 64 := by decide +kernel
theorem part4_1920_128 : rowSet d4 g4 1920 128 := splitTest (a:=64) (b:=64) part4_1920_64 part4_1984_64
theorem part4_1792_256 : rowSet d4 g4 1792 256 := splitTest (a:=128) (b:=128) part4_1792_128 part4_1920_128
theorem part4_1536_512 : rowSet d4 g4 1536 512 := splitTest (a:=256) (b:=256) part4_1536_256 part4_1792_256
theorem part4_1024_1024 : rowSet d4 g4 1024 1024 := splitTest (a:=512) (b:=512) part4_1024_512 part4_1536_512
theorem part4_0_2048 : rowSet d4 g4 0 2048 := splitTest (a:=1024) (b:=1024) part4_0_1024 part4_1024_1024
end F5
