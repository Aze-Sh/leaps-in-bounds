import Data30
namespace G30
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
theorem part2_0_32 : rowSet d2 e2 y2 0 32 := by decide +kernel
theorem part2_32_32 : rowSet d2 e2 y2 32 32 := by decide +kernel
theorem part2_0_64 : rowSet d2 e2 y2 0 64 := splitTest (a:=32) (b:=32) part2_0_32 part2_32_32
theorem part2_64_32 : rowSet d2 e2 y2 64 32 := by decide +kernel
theorem part2_96_32 : rowSet d2 e2 y2 96 32 := by decide +kernel
theorem part2_64_64 : rowSet d2 e2 y2 64 64 := splitTest (a:=32) (b:=32) part2_64_32 part2_96_32
theorem part2_0_128 : rowSet d2 e2 y2 0 128 := splitTest (a:=64) (b:=64) part2_0_64 part2_64_64
theorem part2_128_32 : rowSet d2 e2 y2 128 32 := by decide +kernel
theorem part2_160_32 : rowSet d2 e2 y2 160 32 := by decide +kernel
theorem part2_128_64 : rowSet d2 e2 y2 128 64 := splitTest (a:=32) (b:=32) part2_128_32 part2_160_32
theorem part2_192_32 : rowSet d2 e2 y2 192 32 := by decide +kernel
theorem part2_224_32 : rowSet d2 e2 y2 224 32 := by decide +kernel
theorem part2_192_64 : rowSet d2 e2 y2 192 64 := splitTest (a:=32) (b:=32) part2_192_32 part2_224_32
theorem part2_128_128 : rowSet d2 e2 y2 128 128 := splitTest (a:=64) (b:=64) part2_128_64 part2_192_64
theorem part2_0_256 : rowSet d2 e2 y2 0 256 := splitTest (a:=128) (b:=128) part2_0_128 part2_128_128
theorem part2_256_32 : rowSet d2 e2 y2 256 32 := by decide +kernel
theorem part2_288_32 : rowSet d2 e2 y2 288 32 := by decide +kernel
theorem part2_256_64 : rowSet d2 e2 y2 256 64 := splitTest (a:=32) (b:=32) part2_256_32 part2_288_32
theorem part2_320_32 : rowSet d2 e2 y2 320 32 := by decide +kernel
theorem part2_352_32 : rowSet d2 e2 y2 352 32 := by decide +kernel
theorem part2_320_64 : rowSet d2 e2 y2 320 64 := splitTest (a:=32) (b:=32) part2_320_32 part2_352_32
theorem part2_256_128 : rowSet d2 e2 y2 256 128 := splitTest (a:=64) (b:=64) part2_256_64 part2_320_64
theorem part2_384_32 : rowSet d2 e2 y2 384 32 := by decide +kernel
theorem part2_416_32 : rowSet d2 e2 y2 416 32 := by decide +kernel
theorem part2_384_64 : rowSet d2 e2 y2 384 64 := splitTest (a:=32) (b:=32) part2_384_32 part2_416_32
theorem part2_448_32 : rowSet d2 e2 y2 448 32 := by decide +kernel
theorem part2_480_32 : rowSet d2 e2 y2 480 32 := by decide +kernel
theorem part2_448_64 : rowSet d2 e2 y2 448 64 := splitTest (a:=32) (b:=32) part2_448_32 part2_480_32
theorem part2_384_128 : rowSet d2 e2 y2 384 128 := splitTest (a:=64) (b:=64) part2_384_64 part2_448_64
theorem part2_256_256 : rowSet d2 e2 y2 256 256 := splitTest (a:=128) (b:=128) part2_256_128 part2_384_128
theorem part2_0_512 : rowSet d2 e2 y2 0 512 := splitTest (a:=256) (b:=256) part2_0_256 part2_256_256
theorem part2_512_32 : rowSet d2 e2 y2 512 32 := by decide +kernel
theorem part2_544_32 : rowSet d2 e2 y2 544 32 := by decide +kernel
theorem part2_512_64 : rowSet d2 e2 y2 512 64 := splitTest (a:=32) (b:=32) part2_512_32 part2_544_32
theorem part2_576_32 : rowSet d2 e2 y2 576 32 := by decide +kernel
theorem part2_608_32 : rowSet d2 e2 y2 608 32 := by decide +kernel
theorem part2_576_64 : rowSet d2 e2 y2 576 64 := splitTest (a:=32) (b:=32) part2_576_32 part2_608_32
theorem part2_512_128 : rowSet d2 e2 y2 512 128 := splitTest (a:=64) (b:=64) part2_512_64 part2_576_64
theorem part2_640_32 : rowSet d2 e2 y2 640 32 := by decide +kernel
theorem part2_672_32 : rowSet d2 e2 y2 672 32 := by decide +kernel
theorem part2_640_64 : rowSet d2 e2 y2 640 64 := splitTest (a:=32) (b:=32) part2_640_32 part2_672_32
theorem part2_704_32 : rowSet d2 e2 y2 704 32 := by decide +kernel
theorem part2_736_32 : rowSet d2 e2 y2 736 32 := by decide +kernel
theorem part2_704_64 : rowSet d2 e2 y2 704 64 := splitTest (a:=32) (b:=32) part2_704_32 part2_736_32
theorem part2_640_128 : rowSet d2 e2 y2 640 128 := splitTest (a:=64) (b:=64) part2_640_64 part2_704_64
theorem part2_512_256 : rowSet d2 e2 y2 512 256 := splitTest (a:=128) (b:=128) part2_512_128 part2_640_128
theorem part2_768_32 : rowSet d2 e2 y2 768 32 := by decide +kernel
theorem part2_800_32 : rowSet d2 e2 y2 800 32 := by decide +kernel
theorem part2_768_64 : rowSet d2 e2 y2 768 64 := splitTest (a:=32) (b:=32) part2_768_32 part2_800_32
theorem part2_832_32 : rowSet d2 e2 y2 832 32 := by decide +kernel
theorem part2_864_32 : rowSet d2 e2 y2 864 32 := by decide +kernel
theorem part2_832_64 : rowSet d2 e2 y2 832 64 := splitTest (a:=32) (b:=32) part2_832_32 part2_864_32
theorem part2_768_128 : rowSet d2 e2 y2 768 128 := splitTest (a:=64) (b:=64) part2_768_64 part2_832_64
theorem part2_896_32 : rowSet d2 e2 y2 896 32 := by decide +kernel
theorem part2_928_32 : rowSet d2 e2 y2 928 32 := by decide +kernel
theorem part2_896_64 : rowSet d2 e2 y2 896 64 := splitTest (a:=32) (b:=32) part2_896_32 part2_928_32
theorem part2_960_32 : rowSet d2 e2 y2 960 32 := by decide +kernel
theorem part2_992_32 : rowSet d2 e2 y2 992 32 := by decide +kernel
theorem part2_960_64 : rowSet d2 e2 y2 960 64 := splitTest (a:=32) (b:=32) part2_960_32 part2_992_32
theorem part2_896_128 : rowSet d2 e2 y2 896 128 := splitTest (a:=64) (b:=64) part2_896_64 part2_960_64
theorem part2_768_256 : rowSet d2 e2 y2 768 256 := splitTest (a:=128) (b:=128) part2_768_128 part2_896_128
theorem part2_512_512 : rowSet d2 e2 y2 512 512 := splitTest (a:=256) (b:=256) part2_512_256 part2_768_256
theorem part2_0_1024 : rowSet d2 e2 y2 0 1024 := splitTest (a:=512) (b:=512) part2_0_512 part2_512_512
#print axioms part2_0_1024
end G30
