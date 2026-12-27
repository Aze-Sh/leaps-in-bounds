import TabMerge
namespace F5
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000
theorem part3_0_64 : rowSet d3 g3 0 64 := by decide +kernel
theorem part3_64_64 : rowSet d3 g3 64 64 := by decide +kernel
theorem part3_0_128 : rowSet d3 g3 0 128 := splitTest (a:=64) (b:=64) part3_0_64 part3_64_64
theorem part3_128_64 : rowSet d3 g3 128 64 := by decide +kernel
theorem part3_192_64 : rowSet d3 g3 192 64 := by decide +kernel
theorem part3_128_128 : rowSet d3 g3 128 128 := splitTest (a:=64) (b:=64) part3_128_64 part3_192_64
theorem part3_0_256 : rowSet d3 g3 0 256 := splitTest (a:=128) (b:=128) part3_0_128 part3_128_128
theorem part3_256_64 : rowSet d3 g3 256 64 := by decide +kernel
theorem part3_320_64 : rowSet d3 g3 320 64 := by decide +kernel
theorem part3_256_128 : rowSet d3 g3 256 128 := splitTest (a:=64) (b:=64) part3_256_64 part3_320_64
theorem part3_384_64 : rowSet d3 g3 384 64 := by decide +kernel
theorem part3_448_64 : rowSet d3 g3 448 64 := by decide +kernel
theorem part3_384_128 : rowSet d3 g3 384 128 := splitTest (a:=64) (b:=64) part3_384_64 part3_448_64
theorem part3_256_256 : rowSet d3 g3 256 256 := splitTest (a:=128) (b:=128) part3_256_128 part3_384_128
theorem part3_0_512 : rowSet d3 g3 0 512 := splitTest (a:=256) (b:=256) part3_0_256 part3_256_256
theorem part3_512_64 : rowSet d3 g3 512 64 := by decide +kernel
theorem part3_576_64 : rowSet d3 g3 576 64 := by decide +kernel
theorem part3_512_128 : rowSet d3 g3 512 128 := splitTest (a:=64) (b:=64) part3_512_64 part3_576_64
theorem part3_640_64 : rowSet d3 g3 640 64 := by decide +kernel
theorem part3_704_64 : rowSet d3 g3 704 64 := by decide +kernel
theorem part3_640_128 : rowSet d3 g3 640 128 := splitTest (a:=64) (b:=64) part3_640_64 part3_704_64
theorem part3_512_256 : rowSet d3 g3 512 256 := splitTest (a:=128) (b:=128) part3_512_128 part3_640_128
theorem part3_768_64 : rowSet d3 g3 768 64 := by decide +kernel
theorem part3_832_64 : rowSet d3 g3 832 64 := by decide +kernel
theorem part3_768_128 : rowSet d3 g3 768 128 := splitTest (a:=64) (b:=64) part3_768_64 part3_832_64
theorem part3_896_64 : rowSet d3 g3 896 64 := by decide +kernel
theorem part3_960_64 : rowSet d3 g3 960 64 := by decide +kernel
theorem part3_896_128 : rowSet d3 g3 896 128 := splitTest (a:=64) (b:=64) part3_896_64 part3_960_64
theorem part3_768_256 : rowSet d3 g3 768 256 := splitTest (a:=128) (b:=128) part3_768_128 part3_896_128
theorem part3_512_512 : rowSet d3 g3 512 512 := splitTest (a:=256) (b:=256) part3_512_256 part3_768_256
theorem part3_0_1024 : rowSet d3 g3 0 1024 := splitTest (a:=512) (b:=512) part3_0_512 part3_512_512
theorem part3_1024_64 : rowSet d3 g3 1024 64 := by decide +kernel
theorem part3_1088_64 : rowSet d3 g3 1088 64 := by decide +kernel
theorem part3_1024_128 : rowSet d3 g3 1024 128 := splitTest (a:=64) (b:=64) part3_1024_64 part3_1088_64
theorem part3_1152_64 : rowSet d3 g3 1152 64 := by decide +kernel
theorem part3_1216_64 : rowSet d3 g3 1216 64 := by decide +kernel
theorem part3_1152_128 : rowSet d3 g3 1152 128 := splitTest (a:=64) (b:=64) part3_1152_64 part3_1216_64
theorem part3_1024_256 : rowSet d3 g3 1024 256 := splitTest (a:=128) (b:=128) part3_1024_128 part3_1152_128
theorem part3_1280_64 : rowSet d3 g3 1280 64 := by decide +kernel
theorem part3_1344_64 : rowSet d3 g3 1344 64 := by decide +kernel
theorem part3_1280_128 : rowSet d3 g3 1280 128 := splitTest (a:=64) (b:=64) part3_1280_64 part3_1344_64
theorem part3_1408_64 : rowSet d3 g3 1408 64 := by decide +kernel
theorem part3_1472_64 : rowSet d3 g3 1472 64 := by decide +kernel
theorem part3_1408_128 : rowSet d3 g3 1408 128 := splitTest (a:=64) (b:=64) part3_1408_64 part3_1472_64
theorem part3_1280_256 : rowSet d3 g3 1280 256 := splitTest (a:=128) (b:=128) part3_1280_128 part3_1408_128
theorem part3_1024_512 : rowSet d3 g3 1024 512 := splitTest (a:=256) (b:=256) part3_1024_256 part3_1280_256
theorem part3_1536_64 : rowSet d3 g3 1536 64 := by decide +kernel
theorem part3_1600_64 : rowSet d3 g3 1600 64 := by decide +kernel
theorem part3_1536_128 : rowSet d3 g3 1536 128 := splitTest (a:=64) (b:=64) part3_1536_64 part3_1600_64
theorem part3_1664_64 : rowSet d3 g3 1664 64 := by decide +kernel
theorem part3_1728_64 : rowSet d3 g3 1728 64 := by decide +kernel
theorem part3_1664_128 : rowSet d3 g3 1664 128 := splitTest (a:=64) (b:=64) part3_1664_64 part3_1728_64
theorem part3_1536_256 : rowSet d3 g3 1536 256 := splitTest (a:=128) (b:=128) part3_1536_128 part3_1664_128
theorem part3_1792_64 : rowSet d3 g3 1792 64 := by decide +kernel
theorem part3_1856_64 : rowSet d3 g3 1856 64 := by decide +kernel
theorem part3_1792_128 : rowSet d3 g3 1792 128 := splitTest (a:=64) (b:=64) part3_1792_64 part3_1856_64
theorem part3_1920_64 : rowSet d3 g3 1920 64 := by decide +kernel
theorem part3_1984_64 : rowSet d3 g3 1984 64 := by decide +kernel
theorem part3_1920_128 : rowSet d3 g3 1920 128 := splitTest (a:=64) (b:=64) part3_1920_64 part3_1984_64
theorem part3_1792_256 : rowSet d3 g3 1792 256 := splitTest (a:=128) (b:=128) part3_1792_128 part3_1920_128
theorem part3_1536_512 : rowSet d3 g3 1536 512 := splitTest (a:=256) (b:=256) part3_1536_256 part3_1792_256
theorem part3_1024_1024 : rowSet d3 g3 1024 1024 := splitTest (a:=512) (b:=512) part3_1024_512 part3_1536_512
theorem part3_0_2048 : rowSet d3 g3 0 2048 := splitTest (a:=1024) (b:=1024) part3_0_1024 part3_1024_1024
end F5
