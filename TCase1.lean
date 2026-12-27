import TabMerge
namespace F5
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000
theorem part1_0_64 : rowSet d1 g1 0 64 := by decide +kernel
theorem part1_64_64 : rowSet d1 g1 64 64 := by decide +kernel
theorem part1_0_128 : rowSet d1 g1 0 128 := splitTest (a:=64) (b:=64) part1_0_64 part1_64_64
theorem part1_128_64 : rowSet d1 g1 128 64 := by decide +kernel
theorem part1_192_64 : rowSet d1 g1 192 64 := by decide +kernel
theorem part1_128_128 : rowSet d1 g1 128 128 := splitTest (a:=64) (b:=64) part1_128_64 part1_192_64
theorem part1_0_256 : rowSet d1 g1 0 256 := splitTest (a:=128) (b:=128) part1_0_128 part1_128_128
theorem part1_256_64 : rowSet d1 g1 256 64 := by decide +kernel
theorem part1_320_64 : rowSet d1 g1 320 64 := by decide +kernel
theorem part1_256_128 : rowSet d1 g1 256 128 := splitTest (a:=64) (b:=64) part1_256_64 part1_320_64
theorem part1_384_64 : rowSet d1 g1 384 64 := by decide +kernel
theorem part1_448_64 : rowSet d1 g1 448 64 := by decide +kernel
theorem part1_384_128 : rowSet d1 g1 384 128 := splitTest (a:=64) (b:=64) part1_384_64 part1_448_64
theorem part1_256_256 : rowSet d1 g1 256 256 := splitTest (a:=128) (b:=128) part1_256_128 part1_384_128
theorem part1_0_512 : rowSet d1 g1 0 512 := splitTest (a:=256) (b:=256) part1_0_256 part1_256_256
theorem part1_512_64 : rowSet d1 g1 512 64 := by decide +kernel
theorem part1_576_64 : rowSet d1 g1 576 64 := by decide +kernel
theorem part1_512_128 : rowSet d1 g1 512 128 := splitTest (a:=64) (b:=64) part1_512_64 part1_576_64
theorem part1_640_64 : rowSet d1 g1 640 64 := by decide +kernel
theorem part1_704_64 : rowSet d1 g1 704 64 := by decide +kernel
theorem part1_640_128 : rowSet d1 g1 640 128 := splitTest (a:=64) (b:=64) part1_640_64 part1_704_64
theorem part1_512_256 : rowSet d1 g1 512 256 := splitTest (a:=128) (b:=128) part1_512_128 part1_640_128
theorem part1_768_64 : rowSet d1 g1 768 64 := by decide +kernel
theorem part1_832_64 : rowSet d1 g1 832 64 := by decide +kernel
theorem part1_768_128 : rowSet d1 g1 768 128 := splitTest (a:=64) (b:=64) part1_768_64 part1_832_64
theorem part1_896_64 : rowSet d1 g1 896 64 := by decide +kernel
theorem part1_960_64 : rowSet d1 g1 960 64 := by decide +kernel
theorem part1_896_128 : rowSet d1 g1 896 128 := splitTest (a:=64) (b:=64) part1_896_64 part1_960_64
theorem part1_768_256 : rowSet d1 g1 768 256 := splitTest (a:=128) (b:=128) part1_768_128 part1_896_128
theorem part1_512_512 : rowSet d1 g1 512 512 := splitTest (a:=256) (b:=256) part1_512_256 part1_768_256
theorem part1_0_1024 : rowSet d1 g1 0 1024 := splitTest (a:=512) (b:=512) part1_0_512 part1_512_512
theorem part1_1024_64 : rowSet d1 g1 1024 64 := by decide +kernel
theorem part1_1088_64 : rowSet d1 g1 1088 64 := by decide +kernel
theorem part1_1024_128 : rowSet d1 g1 1024 128 := splitTest (a:=64) (b:=64) part1_1024_64 part1_1088_64
theorem part1_1152_64 : rowSet d1 g1 1152 64 := by decide +kernel
theorem part1_1216_64 : rowSet d1 g1 1216 64 := by decide +kernel
theorem part1_1152_128 : rowSet d1 g1 1152 128 := splitTest (a:=64) (b:=64) part1_1152_64 part1_1216_64
theorem part1_1024_256 : rowSet d1 g1 1024 256 := splitTest (a:=128) (b:=128) part1_1024_128 part1_1152_128
theorem part1_1280_64 : rowSet d1 g1 1280 64 := by decide +kernel
theorem part1_1344_64 : rowSet d1 g1 1344 64 := by decide +kernel
theorem part1_1280_128 : rowSet d1 g1 1280 128 := splitTest (a:=64) (b:=64) part1_1280_64 part1_1344_64
theorem part1_1408_64 : rowSet d1 g1 1408 64 := by decide +kernel
theorem part1_1472_64 : rowSet d1 g1 1472 64 := by decide +kernel
theorem part1_1408_128 : rowSet d1 g1 1408 128 := splitTest (a:=64) (b:=64) part1_1408_64 part1_1472_64
theorem part1_1280_256 : rowSet d1 g1 1280 256 := splitTest (a:=128) (b:=128) part1_1280_128 part1_1408_128
theorem part1_1024_512 : rowSet d1 g1 1024 512 := splitTest (a:=256) (b:=256) part1_1024_256 part1_1280_256
theorem part1_1536_64 : rowSet d1 g1 1536 64 := by decide +kernel
theorem part1_1600_64 : rowSet d1 g1 1600 64 := by decide +kernel
theorem part1_1536_128 : rowSet d1 g1 1536 128 := splitTest (a:=64) (b:=64) part1_1536_64 part1_1600_64
theorem part1_1664_64 : rowSet d1 g1 1664 64 := by decide +kernel
theorem part1_1728_64 : rowSet d1 g1 1728 64 := by decide +kernel
theorem part1_1664_128 : rowSet d1 g1 1664 128 := splitTest (a:=64) (b:=64) part1_1664_64 part1_1728_64
theorem part1_1536_256 : rowSet d1 g1 1536 256 := splitTest (a:=128) (b:=128) part1_1536_128 part1_1664_128
theorem part1_1792_64 : rowSet d1 g1 1792 64 := by decide +kernel
theorem part1_1856_64 : rowSet d1 g1 1856 64 := by decide +kernel
theorem part1_1792_128 : rowSet d1 g1 1792 128 := splitTest (a:=64) (b:=64) part1_1792_64 part1_1856_64
theorem part1_1920_64 : rowSet d1 g1 1920 64 := by decide +kernel
theorem part1_1984_64 : rowSet d1 g1 1984 64 := by decide +kernel
theorem part1_1920_128 : rowSet d1 g1 1920 128 := splitTest (a:=64) (b:=64) part1_1920_64 part1_1984_64
theorem part1_1792_256 : rowSet d1 g1 1792 256 := splitTest (a:=128) (b:=128) part1_1792_128 part1_1920_128
theorem part1_1536_512 : rowSet d1 g1 1536 512 := splitTest (a:=256) (b:=256) part1_1536_256 part1_1792_256
theorem part1_1024_1024 : rowSet d1 g1 1024 1024 := splitTest (a:=512) (b:=512) part1_1024_512 part1_1536_512
theorem part1_0_2048 : rowSet d1 g1 0 2048 := splitTest (a:=1024) (b:=1024) part1_0_1024 part1_1024_1024
end F5
