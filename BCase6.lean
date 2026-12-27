import Data30
namespace G30
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
theorem part6_0_32 : rowSet d6 e6 y6 0 32 := by decide +kernel
theorem part6_32_32 : rowSet d6 e6 y6 32 32 := by decide +kernel
theorem part6_0_64 : rowSet d6 e6 y6 0 64 := splitTest (a:=32) (b:=32) part6_0_32 part6_32_32
theorem part6_64_32 : rowSet d6 e6 y6 64 32 := by decide +kernel
theorem part6_96_32 : rowSet d6 e6 y6 96 32 := by decide +kernel
theorem part6_64_64 : rowSet d6 e6 y6 64 64 := splitTest (a:=32) (b:=32) part6_64_32 part6_96_32
theorem part6_0_128 : rowSet d6 e6 y6 0 128 := splitTest (a:=64) (b:=64) part6_0_64 part6_64_64
theorem part6_128_32 : rowSet d6 e6 y6 128 32 := by decide +kernel
theorem part6_160_32 : rowSet d6 e6 y6 160 32 := by decide +kernel
theorem part6_128_64 : rowSet d6 e6 y6 128 64 := splitTest (a:=32) (b:=32) part6_128_32 part6_160_32
theorem part6_192_32 : rowSet d6 e6 y6 192 32 := by decide +kernel
theorem part6_224_32 : rowSet d6 e6 y6 224 32 := by decide +kernel
theorem part6_192_64 : rowSet d6 e6 y6 192 64 := splitTest (a:=32) (b:=32) part6_192_32 part6_224_32
theorem part6_128_128 : rowSet d6 e6 y6 128 128 := splitTest (a:=64) (b:=64) part6_128_64 part6_192_64
theorem part6_0_256 : rowSet d6 e6 y6 0 256 := splitTest (a:=128) (b:=128) part6_0_128 part6_128_128
theorem part6_256_32 : rowSet d6 e6 y6 256 32 := by decide +kernel
theorem part6_288_32 : rowSet d6 e6 y6 288 32 := by decide +kernel
theorem part6_256_64 : rowSet d6 e6 y6 256 64 := splitTest (a:=32) (b:=32) part6_256_32 part6_288_32
theorem part6_320_32 : rowSet d6 e6 y6 320 32 := by decide +kernel
theorem part6_352_32 : rowSet d6 e6 y6 352 32 := by decide +kernel
theorem part6_320_64 : rowSet d6 e6 y6 320 64 := splitTest (a:=32) (b:=32) part6_320_32 part6_352_32
theorem part6_256_128 : rowSet d6 e6 y6 256 128 := splitTest (a:=64) (b:=64) part6_256_64 part6_320_64
theorem part6_384_32 : rowSet d6 e6 y6 384 32 := by decide +kernel
theorem part6_416_32 : rowSet d6 e6 y6 416 32 := by decide +kernel
theorem part6_384_64 : rowSet d6 e6 y6 384 64 := splitTest (a:=32) (b:=32) part6_384_32 part6_416_32
theorem part6_448_32 : rowSet d6 e6 y6 448 32 := by decide +kernel
theorem part6_480_32 : rowSet d6 e6 y6 480 32 := by decide +kernel
theorem part6_448_64 : rowSet d6 e6 y6 448 64 := splitTest (a:=32) (b:=32) part6_448_32 part6_480_32
theorem part6_384_128 : rowSet d6 e6 y6 384 128 := splitTest (a:=64) (b:=64) part6_384_64 part6_448_64
theorem part6_256_256 : rowSet d6 e6 y6 256 256 := splitTest (a:=128) (b:=128) part6_256_128 part6_384_128
theorem part6_0_512 : rowSet d6 e6 y6 0 512 := splitTest (a:=256) (b:=256) part6_0_256 part6_256_256
theorem part6_512_32 : rowSet d6 e6 y6 512 32 := by decide +kernel
theorem part6_544_32 : rowSet d6 e6 y6 544 32 := by decide +kernel
theorem part6_512_64 : rowSet d6 e6 y6 512 64 := splitTest (a:=32) (b:=32) part6_512_32 part6_544_32
theorem part6_576_32 : rowSet d6 e6 y6 576 32 := by decide +kernel
theorem part6_608_32 : rowSet d6 e6 y6 608 32 := by decide +kernel
theorem part6_576_64 : rowSet d6 e6 y6 576 64 := splitTest (a:=32) (b:=32) part6_576_32 part6_608_32
theorem part6_512_128 : rowSet d6 e6 y6 512 128 := splitTest (a:=64) (b:=64) part6_512_64 part6_576_64
theorem part6_640_32 : rowSet d6 e6 y6 640 32 := by decide +kernel
theorem part6_672_32 : rowSet d6 e6 y6 672 32 := by decide +kernel
theorem part6_640_64 : rowSet d6 e6 y6 640 64 := splitTest (a:=32) (b:=32) part6_640_32 part6_672_32
theorem part6_704_32 : rowSet d6 e6 y6 704 32 := by decide +kernel
theorem part6_736_32 : rowSet d6 e6 y6 736 32 := by decide +kernel
theorem part6_704_64 : rowSet d6 e6 y6 704 64 := splitTest (a:=32) (b:=32) part6_704_32 part6_736_32
theorem part6_640_128 : rowSet d6 e6 y6 640 128 := splitTest (a:=64) (b:=64) part6_640_64 part6_704_64
theorem part6_512_256 : rowSet d6 e6 y6 512 256 := splitTest (a:=128) (b:=128) part6_512_128 part6_640_128
theorem part6_768_32 : rowSet d6 e6 y6 768 32 := by decide +kernel
theorem part6_800_32 : rowSet d6 e6 y6 800 32 := by decide +kernel
theorem part6_768_64 : rowSet d6 e6 y6 768 64 := splitTest (a:=32) (b:=32) part6_768_32 part6_800_32
theorem part6_832_32 : rowSet d6 e6 y6 832 32 := by decide +kernel
theorem part6_864_32 : rowSet d6 e6 y6 864 32 := by decide +kernel
theorem part6_832_64 : rowSet d6 e6 y6 832 64 := splitTest (a:=32) (b:=32) part6_832_32 part6_864_32
theorem part6_768_128 : rowSet d6 e6 y6 768 128 := splitTest (a:=64) (b:=64) part6_768_64 part6_832_64
theorem part6_896_32 : rowSet d6 e6 y6 896 32 := by decide +kernel
theorem part6_928_32 : rowSet d6 e6 y6 928 32 := by decide +kernel
theorem part6_896_64 : rowSet d6 e6 y6 896 64 := splitTest (a:=32) (b:=32) part6_896_32 part6_928_32
theorem part6_960_32 : rowSet d6 e6 y6 960 32 := by decide +kernel
theorem part6_992_32 : rowSet d6 e6 y6 992 32 := by decide +kernel
theorem part6_960_64 : rowSet d6 e6 y6 960 64 := splitTest (a:=32) (b:=32) part6_960_32 part6_992_32
theorem part6_896_128 : rowSet d6 e6 y6 896 128 := splitTest (a:=64) (b:=64) part6_896_64 part6_960_64
theorem part6_768_256 : rowSet d6 e6 y6 768 256 := splitTest (a:=128) (b:=128) part6_768_128 part6_896_128
theorem part6_512_512 : rowSet d6 e6 y6 512 512 := splitTest (a:=256) (b:=256) part6_512_256 part6_768_256
theorem part6_0_1024 : rowSet d6 e6 y6 0 1024 := splitTest (a:=512) (b:=512) part6_0_512 part6_512_512
#print axioms part6_0_1024
end G30
