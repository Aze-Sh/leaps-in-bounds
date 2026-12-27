import Data30
namespace G30
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
theorem part4_0_32 : rowSet d4 e4 y4 0 32 := by decide +kernel
theorem part4_32_32 : rowSet d4 e4 y4 32 32 := by decide +kernel
theorem part4_0_64 : rowSet d4 e4 y4 0 64 := splitTest (a:=32) (b:=32) part4_0_32 part4_32_32
theorem part4_64_32 : rowSet d4 e4 y4 64 32 := by decide +kernel
theorem part4_96_32 : rowSet d4 e4 y4 96 32 := by decide +kernel
theorem part4_64_64 : rowSet d4 e4 y4 64 64 := splitTest (a:=32) (b:=32) part4_64_32 part4_96_32
theorem part4_0_128 : rowSet d4 e4 y4 0 128 := splitTest (a:=64) (b:=64) part4_0_64 part4_64_64
theorem part4_128_32 : rowSet d4 e4 y4 128 32 := by decide +kernel
theorem part4_160_32 : rowSet d4 e4 y4 160 32 := by decide +kernel
theorem part4_128_64 : rowSet d4 e4 y4 128 64 := splitTest (a:=32) (b:=32) part4_128_32 part4_160_32
theorem part4_192_32 : rowSet d4 e4 y4 192 32 := by decide +kernel
theorem part4_224_32 : rowSet d4 e4 y4 224 32 := by decide +kernel
theorem part4_192_64 : rowSet d4 e4 y4 192 64 := splitTest (a:=32) (b:=32) part4_192_32 part4_224_32
theorem part4_128_128 : rowSet d4 e4 y4 128 128 := splitTest (a:=64) (b:=64) part4_128_64 part4_192_64
theorem part4_0_256 : rowSet d4 e4 y4 0 256 := splitTest (a:=128) (b:=128) part4_0_128 part4_128_128
theorem part4_256_32 : rowSet d4 e4 y4 256 32 := by decide +kernel
theorem part4_288_32 : rowSet d4 e4 y4 288 32 := by decide +kernel
theorem part4_256_64 : rowSet d4 e4 y4 256 64 := splitTest (a:=32) (b:=32) part4_256_32 part4_288_32
theorem part4_320_32 : rowSet d4 e4 y4 320 32 := by decide +kernel
theorem part4_352_32 : rowSet d4 e4 y4 352 32 := by decide +kernel
theorem part4_320_64 : rowSet d4 e4 y4 320 64 := splitTest (a:=32) (b:=32) part4_320_32 part4_352_32
theorem part4_256_128 : rowSet d4 e4 y4 256 128 := splitTest (a:=64) (b:=64) part4_256_64 part4_320_64
theorem part4_384_32 : rowSet d4 e4 y4 384 32 := by decide +kernel
theorem part4_416_32 : rowSet d4 e4 y4 416 32 := by decide +kernel
theorem part4_384_64 : rowSet d4 e4 y4 384 64 := splitTest (a:=32) (b:=32) part4_384_32 part4_416_32
theorem part4_448_32 : rowSet d4 e4 y4 448 32 := by decide +kernel
theorem part4_480_32 : rowSet d4 e4 y4 480 32 := by decide +kernel
theorem part4_448_64 : rowSet d4 e4 y4 448 64 := splitTest (a:=32) (b:=32) part4_448_32 part4_480_32
theorem part4_384_128 : rowSet d4 e4 y4 384 128 := splitTest (a:=64) (b:=64) part4_384_64 part4_448_64
theorem part4_256_256 : rowSet d4 e4 y4 256 256 := splitTest (a:=128) (b:=128) part4_256_128 part4_384_128
theorem part4_0_512 : rowSet d4 e4 y4 0 512 := splitTest (a:=256) (b:=256) part4_0_256 part4_256_256
theorem part4_512_32 : rowSet d4 e4 y4 512 32 := by decide +kernel
theorem part4_544_32 : rowSet d4 e4 y4 544 32 := by decide +kernel
theorem part4_512_64 : rowSet d4 e4 y4 512 64 := splitTest (a:=32) (b:=32) part4_512_32 part4_544_32
theorem part4_576_32 : rowSet d4 e4 y4 576 32 := by decide +kernel
theorem part4_608_32 : rowSet d4 e4 y4 608 32 := by decide +kernel
theorem part4_576_64 : rowSet d4 e4 y4 576 64 := splitTest (a:=32) (b:=32) part4_576_32 part4_608_32
theorem part4_512_128 : rowSet d4 e4 y4 512 128 := splitTest (a:=64) (b:=64) part4_512_64 part4_576_64
theorem part4_640_32 : rowSet d4 e4 y4 640 32 := by decide +kernel
theorem part4_672_32 : rowSet d4 e4 y4 672 32 := by decide +kernel
theorem part4_640_64 : rowSet d4 e4 y4 640 64 := splitTest (a:=32) (b:=32) part4_640_32 part4_672_32
theorem part4_704_32 : rowSet d4 e4 y4 704 32 := by decide +kernel
theorem part4_736_32 : rowSet d4 e4 y4 736 32 := by decide +kernel
theorem part4_704_64 : rowSet d4 e4 y4 704 64 := splitTest (a:=32) (b:=32) part4_704_32 part4_736_32
theorem part4_640_128 : rowSet d4 e4 y4 640 128 := splitTest (a:=64) (b:=64) part4_640_64 part4_704_64
theorem part4_512_256 : rowSet d4 e4 y4 512 256 := splitTest (a:=128) (b:=128) part4_512_128 part4_640_128
theorem part4_768_32 : rowSet d4 e4 y4 768 32 := by decide +kernel
theorem part4_800_32 : rowSet d4 e4 y4 800 32 := by decide +kernel
theorem part4_768_64 : rowSet d4 e4 y4 768 64 := splitTest (a:=32) (b:=32) part4_768_32 part4_800_32
theorem part4_832_32 : rowSet d4 e4 y4 832 32 := by decide +kernel
theorem part4_864_32 : rowSet d4 e4 y4 864 32 := by decide +kernel
theorem part4_832_64 : rowSet d4 e4 y4 832 64 := splitTest (a:=32) (b:=32) part4_832_32 part4_864_32
theorem part4_768_128 : rowSet d4 e4 y4 768 128 := splitTest (a:=64) (b:=64) part4_768_64 part4_832_64
theorem part4_896_32 : rowSet d4 e4 y4 896 32 := by decide +kernel
theorem part4_928_32 : rowSet d4 e4 y4 928 32 := by decide +kernel
theorem part4_896_64 : rowSet d4 e4 y4 896 64 := splitTest (a:=32) (b:=32) part4_896_32 part4_928_32
theorem part4_960_32 : rowSet d4 e4 y4 960 32 := by decide +kernel
theorem part4_992_32 : rowSet d4 e4 y4 992 32 := by decide +kernel
theorem part4_960_64 : rowSet d4 e4 y4 960 64 := splitTest (a:=32) (b:=32) part4_960_32 part4_992_32
theorem part4_896_128 : rowSet d4 e4 y4 896 128 := splitTest (a:=64) (b:=64) part4_896_64 part4_960_64
theorem part4_768_256 : rowSet d4 e4 y4 768 256 := splitTest (a:=128) (b:=128) part4_768_128 part4_896_128
theorem part4_512_512 : rowSet d4 e4 y4 512 512 := splitTest (a:=256) (b:=256) part4_512_256 part4_768_256
theorem part4_0_1024 : rowSet d4 e4 y4 0 1024 := splitTest (a:=512) (b:=512) part4_0_512 part4_512_512
#print axioms part4_0_1024
end G30
