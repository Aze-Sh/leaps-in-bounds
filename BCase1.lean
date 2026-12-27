import Data30
namespace G30
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
theorem part1_0_32 : rowSet d1 e1 y1 0 32 := by decide +kernel
theorem part1_32_32 : rowSet d1 e1 y1 32 32 := by decide +kernel
theorem part1_0_64 : rowSet d1 e1 y1 0 64 := splitTest (a:=32) (b:=32) part1_0_32 part1_32_32
theorem part1_64_32 : rowSet d1 e1 y1 64 32 := by decide +kernel
theorem part1_96_32 : rowSet d1 e1 y1 96 32 := by decide +kernel
theorem part1_64_64 : rowSet d1 e1 y1 64 64 := splitTest (a:=32) (b:=32) part1_64_32 part1_96_32
theorem part1_0_128 : rowSet d1 e1 y1 0 128 := splitTest (a:=64) (b:=64) part1_0_64 part1_64_64
theorem part1_128_32 : rowSet d1 e1 y1 128 32 := by decide +kernel
theorem part1_160_32 : rowSet d1 e1 y1 160 32 := by decide +kernel
theorem part1_128_64 : rowSet d1 e1 y1 128 64 := splitTest (a:=32) (b:=32) part1_128_32 part1_160_32
theorem part1_192_32 : rowSet d1 e1 y1 192 32 := by decide +kernel
theorem part1_224_32 : rowSet d1 e1 y1 224 32 := by decide +kernel
theorem part1_192_64 : rowSet d1 e1 y1 192 64 := splitTest (a:=32) (b:=32) part1_192_32 part1_224_32
theorem part1_128_128 : rowSet d1 e1 y1 128 128 := splitTest (a:=64) (b:=64) part1_128_64 part1_192_64
theorem part1_0_256 : rowSet d1 e1 y1 0 256 := splitTest (a:=128) (b:=128) part1_0_128 part1_128_128
theorem part1_256_32 : rowSet d1 e1 y1 256 32 := by decide +kernel
theorem part1_288_32 : rowSet d1 e1 y1 288 32 := by decide +kernel
theorem part1_256_64 : rowSet d1 e1 y1 256 64 := splitTest (a:=32) (b:=32) part1_256_32 part1_288_32
theorem part1_320_32 : rowSet d1 e1 y1 320 32 := by decide +kernel
theorem part1_352_32 : rowSet d1 e1 y1 352 32 := by decide +kernel
theorem part1_320_64 : rowSet d1 e1 y1 320 64 := splitTest (a:=32) (b:=32) part1_320_32 part1_352_32
theorem part1_256_128 : rowSet d1 e1 y1 256 128 := splitTest (a:=64) (b:=64) part1_256_64 part1_320_64
theorem part1_384_32 : rowSet d1 e1 y1 384 32 := by decide +kernel
theorem part1_416_32 : rowSet d1 e1 y1 416 32 := by decide +kernel
theorem part1_384_64 : rowSet d1 e1 y1 384 64 := splitTest (a:=32) (b:=32) part1_384_32 part1_416_32
theorem part1_448_32 : rowSet d1 e1 y1 448 32 := by decide +kernel
theorem part1_480_32 : rowSet d1 e1 y1 480 32 := by decide +kernel
theorem part1_448_64 : rowSet d1 e1 y1 448 64 := splitTest (a:=32) (b:=32) part1_448_32 part1_480_32
theorem part1_384_128 : rowSet d1 e1 y1 384 128 := splitTest (a:=64) (b:=64) part1_384_64 part1_448_64
theorem part1_256_256 : rowSet d1 e1 y1 256 256 := splitTest (a:=128) (b:=128) part1_256_128 part1_384_128
theorem part1_0_512 : rowSet d1 e1 y1 0 512 := splitTest (a:=256) (b:=256) part1_0_256 part1_256_256
theorem part1_512_32 : rowSet d1 e1 y1 512 32 := by decide +kernel
theorem part1_544_32 : rowSet d1 e1 y1 544 32 := by decide +kernel
theorem part1_512_64 : rowSet d1 e1 y1 512 64 := splitTest (a:=32) (b:=32) part1_512_32 part1_544_32
theorem part1_576_32 : rowSet d1 e1 y1 576 32 := by decide +kernel
theorem part1_608_32 : rowSet d1 e1 y1 608 32 := by decide +kernel
theorem part1_576_64 : rowSet d1 e1 y1 576 64 := splitTest (a:=32) (b:=32) part1_576_32 part1_608_32
theorem part1_512_128 : rowSet d1 e1 y1 512 128 := splitTest (a:=64) (b:=64) part1_512_64 part1_576_64
theorem part1_640_32 : rowSet d1 e1 y1 640 32 := by decide +kernel
theorem part1_672_32 : rowSet d1 e1 y1 672 32 := by decide +kernel
theorem part1_640_64 : rowSet d1 e1 y1 640 64 := splitTest (a:=32) (b:=32) part1_640_32 part1_672_32
theorem part1_704_32 : rowSet d1 e1 y1 704 32 := by decide +kernel
theorem part1_736_32 : rowSet d1 e1 y1 736 32 := by decide +kernel
theorem part1_704_64 : rowSet d1 e1 y1 704 64 := splitTest (a:=32) (b:=32) part1_704_32 part1_736_32
theorem part1_640_128 : rowSet d1 e1 y1 640 128 := splitTest (a:=64) (b:=64) part1_640_64 part1_704_64
theorem part1_512_256 : rowSet d1 e1 y1 512 256 := splitTest (a:=128) (b:=128) part1_512_128 part1_640_128
theorem part1_768_32 : rowSet d1 e1 y1 768 32 := by decide +kernel
theorem part1_800_32 : rowSet d1 e1 y1 800 32 := by decide +kernel
theorem part1_768_64 : rowSet d1 e1 y1 768 64 := splitTest (a:=32) (b:=32) part1_768_32 part1_800_32
theorem part1_832_32 : rowSet d1 e1 y1 832 32 := by decide +kernel
theorem part1_864_32 : rowSet d1 e1 y1 864 32 := by decide +kernel
theorem part1_832_64 : rowSet d1 e1 y1 832 64 := splitTest (a:=32) (b:=32) part1_832_32 part1_864_32
theorem part1_768_128 : rowSet d1 e1 y1 768 128 := splitTest (a:=64) (b:=64) part1_768_64 part1_832_64
theorem part1_896_32 : rowSet d1 e1 y1 896 32 := by decide +kernel
theorem part1_928_32 : rowSet d1 e1 y1 928 32 := by decide +kernel
theorem part1_896_64 : rowSet d1 e1 y1 896 64 := splitTest (a:=32) (b:=32) part1_896_32 part1_928_32
theorem part1_960_32 : rowSet d1 e1 y1 960 32 := by decide +kernel
theorem part1_992_32 : rowSet d1 e1 y1 992 32 := by decide +kernel
theorem part1_960_64 : rowSet d1 e1 y1 960 64 := splitTest (a:=32) (b:=32) part1_960_32 part1_992_32
theorem part1_896_128 : rowSet d1 e1 y1 896 128 := splitTest (a:=64) (b:=64) part1_896_64 part1_960_64
theorem part1_768_256 : rowSet d1 e1 y1 768 256 := splitTest (a:=128) (b:=128) part1_768_128 part1_896_128
theorem part1_512_512 : rowSet d1 e1 y1 512 512 := splitTest (a:=256) (b:=256) part1_512_256 part1_768_256
theorem part1_0_1024 : rowSet d1 e1 y1 0 1024 := splitTest (a:=512) (b:=512) part1_0_512 part1_512_512
#print axioms part1_0_1024
end G30
