import TabMerge
namespace F5
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000
theorem part2_0_64 : rowSet d2 g2 0 64 := by decide +kernel
theorem part2_64_64 : rowSet d2 g2 64 64 := by decide +kernel
theorem part2_0_128 : rowSet d2 g2 0 128 := splitTest (a:=64) (b:=64) part2_0_64 part2_64_64
theorem part2_128_64 : rowSet d2 g2 128 64 := by decide +kernel
theorem part2_192_64 : rowSet d2 g2 192 64 := by decide +kernel
theorem part2_128_128 : rowSet d2 g2 128 128 := splitTest (a:=64) (b:=64) part2_128_64 part2_192_64
theorem part2_0_256 : rowSet d2 g2 0 256 := splitTest (a:=128) (b:=128) part2_0_128 part2_128_128
theorem part2_256_64 : rowSet d2 g2 256 64 := by decide +kernel
theorem part2_320_64 : rowSet d2 g2 320 64 := by decide +kernel
theorem part2_256_128 : rowSet d2 g2 256 128 := splitTest (a:=64) (b:=64) part2_256_64 part2_320_64
theorem part2_384_64 : rowSet d2 g2 384 64 := by decide +kernel
theorem part2_448_64 : rowSet d2 g2 448 64 := by decide +kernel
theorem part2_384_128 : rowSet d2 g2 384 128 := splitTest (a:=64) (b:=64) part2_384_64 part2_448_64
theorem part2_256_256 : rowSet d2 g2 256 256 := splitTest (a:=128) (b:=128) part2_256_128 part2_384_128
theorem part2_0_512 : rowSet d2 g2 0 512 := splitTest (a:=256) (b:=256) part2_0_256 part2_256_256
theorem part2_512_64 : rowSet d2 g2 512 64 := by decide +kernel
theorem part2_576_64 : rowSet d2 g2 576 64 := by decide +kernel
theorem part2_512_128 : rowSet d2 g2 512 128 := splitTest (a:=64) (b:=64) part2_512_64 part2_576_64
theorem part2_640_64 : rowSet d2 g2 640 64 := by decide +kernel
theorem part2_704_64 : rowSet d2 g2 704 64 := by decide +kernel
theorem part2_640_128 : rowSet d2 g2 640 128 := splitTest (a:=64) (b:=64) part2_640_64 part2_704_64
theorem part2_512_256 : rowSet d2 g2 512 256 := splitTest (a:=128) (b:=128) part2_512_128 part2_640_128
theorem part2_768_64 : rowSet d2 g2 768 64 := by decide +kernel
theorem part2_832_64 : rowSet d2 g2 832 64 := by decide +kernel
theorem part2_768_128 : rowSet d2 g2 768 128 := splitTest (a:=64) (b:=64) part2_768_64 part2_832_64
theorem part2_896_64 : rowSet d2 g2 896 64 := by decide +kernel
theorem part2_960_64 : rowSet d2 g2 960 64 := by decide +kernel
theorem part2_896_128 : rowSet d2 g2 896 128 := splitTest (a:=64) (b:=64) part2_896_64 part2_960_64
theorem part2_768_256 : rowSet d2 g2 768 256 := splitTest (a:=128) (b:=128) part2_768_128 part2_896_128
theorem part2_512_512 : rowSet d2 g2 512 512 := splitTest (a:=256) (b:=256) part2_512_256 part2_768_256
theorem part2_0_1024 : rowSet d2 g2 0 1024 := splitTest (a:=512) (b:=512) part2_0_512 part2_512_512
theorem part2_1024_64 : rowSet d2 g2 1024 64 := by decide +kernel
theorem part2_1088_64 : rowSet d2 g2 1088 64 := by decide +kernel
theorem part2_1024_128 : rowSet d2 g2 1024 128 := splitTest (a:=64) (b:=64) part2_1024_64 part2_1088_64
theorem part2_1152_64 : rowSet d2 g2 1152 64 := by decide +kernel
theorem part2_1216_64 : rowSet d2 g2 1216 64 := by decide +kernel
theorem part2_1152_128 : rowSet d2 g2 1152 128 := splitTest (a:=64) (b:=64) part2_1152_64 part2_1216_64
theorem part2_1024_256 : rowSet d2 g2 1024 256 := splitTest (a:=128) (b:=128) part2_1024_128 part2_1152_128
theorem part2_1280_64 : rowSet d2 g2 1280 64 := by decide +kernel
theorem part2_1344_64 : rowSet d2 g2 1344 64 := by decide +kernel
theorem part2_1280_128 : rowSet d2 g2 1280 128 := splitTest (a:=64) (b:=64) part2_1280_64 part2_1344_64
theorem part2_1408_64 : rowSet d2 g2 1408 64 := by decide +kernel
theorem part2_1472_64 : rowSet d2 g2 1472 64 := by decide +kernel
theorem part2_1408_128 : rowSet d2 g2 1408 128 := splitTest (a:=64) (b:=64) part2_1408_64 part2_1472_64
theorem part2_1280_256 : rowSet d2 g2 1280 256 := splitTest (a:=128) (b:=128) part2_1280_128 part2_1408_128
theorem part2_1024_512 : rowSet d2 g2 1024 512 := splitTest (a:=256) (b:=256) part2_1024_256 part2_1280_256
theorem part2_1536_64 : rowSet d2 g2 1536 64 := by decide +kernel
theorem part2_1600_64 : rowSet d2 g2 1600 64 := by decide +kernel
theorem part2_1536_128 : rowSet d2 g2 1536 128 := splitTest (a:=64) (b:=64) part2_1536_64 part2_1600_64
theorem part2_1664_64 : rowSet d2 g2 1664 64 := by decide +kernel
theorem part2_1728_64 : rowSet d2 g2 1728 64 := by decide +kernel
theorem part2_1664_128 : rowSet d2 g2 1664 128 := splitTest (a:=64) (b:=64) part2_1664_64 part2_1728_64
theorem part2_1536_256 : rowSet d2 g2 1536 256 := splitTest (a:=128) (b:=128) part2_1536_128 part2_1664_128
theorem part2_1792_64 : rowSet d2 g2 1792 64 := by decide +kernel
theorem part2_1856_64 : rowSet d2 g2 1856 64 := by decide +kernel
theorem part2_1792_128 : rowSet d2 g2 1792 128 := splitTest (a:=64) (b:=64) part2_1792_64 part2_1856_64
theorem part2_1920_64 : rowSet d2 g2 1920 64 := by decide +kernel
theorem part2_1984_64 : rowSet d2 g2 1984 64 := by decide +kernel
theorem part2_1920_128 : rowSet d2 g2 1920 128 := splitTest (a:=64) (b:=64) part2_1920_64 part2_1984_64
theorem part2_1792_256 : rowSet d2 g2 1792 256 := splitTest (a:=128) (b:=128) part2_1792_128 part2_1920_128
theorem part2_1536_512 : rowSet d2 g2 1536 512 := splitTest (a:=256) (b:=256) part2_1536_256 part2_1792_256
theorem part2_1024_1024 : rowSet d2 g2 1024 1024 := splitTest (a:=512) (b:=512) part2_1024_512 part2_1536_512
theorem part2_0_2048 : rowSet d2 g2 0 2048 := splitTest (a:=1024) (b:=1024) part2_0_1024 part2_1024_1024
end F5
