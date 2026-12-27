import Data30
namespace G30
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
theorem part5_0_32 : rowSet d5 e5 y5 0 32 := by decide +kernel
theorem part5_32_32 : rowSet d5 e5 y5 32 32 := by decide +kernel
theorem part5_0_64 : rowSet d5 e5 y5 0 64 := splitTest (a:=32) (b:=32) part5_0_32 part5_32_32
theorem part5_64_32 : rowSet d5 e5 y5 64 32 := by decide +kernel
theorem part5_96_32 : rowSet d5 e5 y5 96 32 := by decide +kernel
theorem part5_64_64 : rowSet d5 e5 y5 64 64 := splitTest (a:=32) (b:=32) part5_64_32 part5_96_32
theorem part5_0_128 : rowSet d5 e5 y5 0 128 := splitTest (a:=64) (b:=64) part5_0_64 part5_64_64
theorem part5_128_32 : rowSet d5 e5 y5 128 32 := by decide +kernel
theorem part5_160_32 : rowSet d5 e5 y5 160 32 := by decide +kernel
theorem part5_128_64 : rowSet d5 e5 y5 128 64 := splitTest (a:=32) (b:=32) part5_128_32 part5_160_32
theorem part5_192_32 : rowSet d5 e5 y5 192 32 := by decide +kernel
theorem part5_224_32 : rowSet d5 e5 y5 224 32 := by decide +kernel
theorem part5_192_64 : rowSet d5 e5 y5 192 64 := splitTest (a:=32) (b:=32) part5_192_32 part5_224_32
theorem part5_128_128 : rowSet d5 e5 y5 128 128 := splitTest (a:=64) (b:=64) part5_128_64 part5_192_64
theorem part5_0_256 : rowSet d5 e5 y5 0 256 := splitTest (a:=128) (b:=128) part5_0_128 part5_128_128
theorem part5_256_32 : rowSet d5 e5 y5 256 32 := by decide +kernel
theorem part5_288_32 : rowSet d5 e5 y5 288 32 := by decide +kernel
theorem part5_256_64 : rowSet d5 e5 y5 256 64 := splitTest (a:=32) (b:=32) part5_256_32 part5_288_32
theorem part5_320_32 : rowSet d5 e5 y5 320 32 := by decide +kernel
theorem part5_352_32 : rowSet d5 e5 y5 352 32 := by decide +kernel
theorem part5_320_64 : rowSet d5 e5 y5 320 64 := splitTest (a:=32) (b:=32) part5_320_32 part5_352_32
theorem part5_256_128 : rowSet d5 e5 y5 256 128 := splitTest (a:=64) (b:=64) part5_256_64 part5_320_64
theorem part5_384_32 : rowSet d5 e5 y5 384 32 := by decide +kernel
theorem part5_416_32 : rowSet d5 e5 y5 416 32 := by decide +kernel
theorem part5_384_64 : rowSet d5 e5 y5 384 64 := splitTest (a:=32) (b:=32) part5_384_32 part5_416_32
theorem part5_448_32 : rowSet d5 e5 y5 448 32 := by decide +kernel
theorem part5_480_32 : rowSet d5 e5 y5 480 32 := by decide +kernel
theorem part5_448_64 : rowSet d5 e5 y5 448 64 := splitTest (a:=32) (b:=32) part5_448_32 part5_480_32
theorem part5_384_128 : rowSet d5 e5 y5 384 128 := splitTest (a:=64) (b:=64) part5_384_64 part5_448_64
theorem part5_256_256 : rowSet d5 e5 y5 256 256 := splitTest (a:=128) (b:=128) part5_256_128 part5_384_128
theorem part5_0_512 : rowSet d5 e5 y5 0 512 := splitTest (a:=256) (b:=256) part5_0_256 part5_256_256
theorem part5_512_32 : rowSet d5 e5 y5 512 32 := by decide +kernel
theorem part5_544_32 : rowSet d5 e5 y5 544 32 := by decide +kernel
theorem part5_512_64 : rowSet d5 e5 y5 512 64 := splitTest (a:=32) (b:=32) part5_512_32 part5_544_32
theorem part5_576_32 : rowSet d5 e5 y5 576 32 := by decide +kernel
theorem part5_608_32 : rowSet d5 e5 y5 608 32 := by decide +kernel
theorem part5_576_64 : rowSet d5 e5 y5 576 64 := splitTest (a:=32) (b:=32) part5_576_32 part5_608_32
theorem part5_512_128 : rowSet d5 e5 y5 512 128 := splitTest (a:=64) (b:=64) part5_512_64 part5_576_64
theorem part5_640_32 : rowSet d5 e5 y5 640 32 := by decide +kernel
theorem part5_672_32 : rowSet d5 e5 y5 672 32 := by decide +kernel
theorem part5_640_64 : rowSet d5 e5 y5 640 64 := splitTest (a:=32) (b:=32) part5_640_32 part5_672_32
theorem part5_704_32 : rowSet d5 e5 y5 704 32 := by decide +kernel
theorem part5_736_32 : rowSet d5 e5 y5 736 32 := by decide +kernel
theorem part5_704_64 : rowSet d5 e5 y5 704 64 := splitTest (a:=32) (b:=32) part5_704_32 part5_736_32
theorem part5_640_128 : rowSet d5 e5 y5 640 128 := splitTest (a:=64) (b:=64) part5_640_64 part5_704_64
theorem part5_512_256 : rowSet d5 e5 y5 512 256 := splitTest (a:=128) (b:=128) part5_512_128 part5_640_128
theorem part5_768_32 : rowSet d5 e5 y5 768 32 := by decide +kernel
theorem part5_800_32 : rowSet d5 e5 y5 800 32 := by decide +kernel
theorem part5_768_64 : rowSet d5 e5 y5 768 64 := splitTest (a:=32) (b:=32) part5_768_32 part5_800_32
theorem part5_832_32 : rowSet d5 e5 y5 832 32 := by decide +kernel
theorem part5_864_32 : rowSet d5 e5 y5 864 32 := by decide +kernel
theorem part5_832_64 : rowSet d5 e5 y5 832 64 := splitTest (a:=32) (b:=32) part5_832_32 part5_864_32
theorem part5_768_128 : rowSet d5 e5 y5 768 128 := splitTest (a:=64) (b:=64) part5_768_64 part5_832_64
theorem part5_896_32 : rowSet d5 e5 y5 896 32 := by decide +kernel
theorem part5_928_32 : rowSet d5 e5 y5 928 32 := by decide +kernel
theorem part5_896_64 : rowSet d5 e5 y5 896 64 := splitTest (a:=32) (b:=32) part5_896_32 part5_928_32
theorem part5_960_32 : rowSet d5 e5 y5 960 32 := by decide +kernel
theorem part5_992_32 : rowSet d5 e5 y5 992 32 := by decide +kernel
theorem part5_960_64 : rowSet d5 e5 y5 960 64 := splitTest (a:=32) (b:=32) part5_960_32 part5_992_32
theorem part5_896_128 : rowSet d5 e5 y5 896 128 := splitTest (a:=64) (b:=64) part5_896_64 part5_960_64
theorem part5_768_256 : rowSet d5 e5 y5 768 256 := splitTest (a:=128) (b:=128) part5_768_128 part5_896_128
theorem part5_512_512 : rowSet d5 e5 y5 512 512 := splitTest (a:=256) (b:=256) part5_512_256 part5_768_256
theorem part5_0_1024 : rowSet d5 e5 y5 0 1024 := splitTest (a:=512) (b:=512) part5_0_512 part5_512_512
#print axioms part5_0_1024
end G30
