import Data30
namespace G30
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
theorem part3_0_32 : rowSet d3 e3 y3 0 32 := by decide +kernel
theorem part3_32_32 : rowSet d3 e3 y3 32 32 := by decide +kernel
theorem part3_0_64 : rowSet d3 e3 y3 0 64 := splitTest (a:=32) (b:=32) part3_0_32 part3_32_32
theorem part3_64_32 : rowSet d3 e3 y3 64 32 := by decide +kernel
theorem part3_96_32 : rowSet d3 e3 y3 96 32 := by decide +kernel
theorem part3_64_64 : rowSet d3 e3 y3 64 64 := splitTest (a:=32) (b:=32) part3_64_32 part3_96_32
theorem part3_0_128 : rowSet d3 e3 y3 0 128 := splitTest (a:=64) (b:=64) part3_0_64 part3_64_64
theorem part3_128_32 : rowSet d3 e3 y3 128 32 := by decide +kernel
theorem part3_160_32 : rowSet d3 e3 y3 160 32 := by decide +kernel
theorem part3_128_64 : rowSet d3 e3 y3 128 64 := splitTest (a:=32) (b:=32) part3_128_32 part3_160_32
theorem part3_192_32 : rowSet d3 e3 y3 192 32 := by decide +kernel
theorem part3_224_32 : rowSet d3 e3 y3 224 32 := by decide +kernel
theorem part3_192_64 : rowSet d3 e3 y3 192 64 := splitTest (a:=32) (b:=32) part3_192_32 part3_224_32
theorem part3_128_128 : rowSet d3 e3 y3 128 128 := splitTest (a:=64) (b:=64) part3_128_64 part3_192_64
theorem part3_0_256 : rowSet d3 e3 y3 0 256 := splitTest (a:=128) (b:=128) part3_0_128 part3_128_128
theorem part3_256_32 : rowSet d3 e3 y3 256 32 := by decide +kernel
theorem part3_288_32 : rowSet d3 e3 y3 288 32 := by decide +kernel
theorem part3_256_64 : rowSet d3 e3 y3 256 64 := splitTest (a:=32) (b:=32) part3_256_32 part3_288_32
theorem part3_320_32 : rowSet d3 e3 y3 320 32 := by decide +kernel
theorem part3_352_32 : rowSet d3 e3 y3 352 32 := by decide +kernel
theorem part3_320_64 : rowSet d3 e3 y3 320 64 := splitTest (a:=32) (b:=32) part3_320_32 part3_352_32
theorem part3_256_128 : rowSet d3 e3 y3 256 128 := splitTest (a:=64) (b:=64) part3_256_64 part3_320_64
theorem part3_384_32 : rowSet d3 e3 y3 384 32 := by decide +kernel
theorem part3_416_32 : rowSet d3 e3 y3 416 32 := by decide +kernel
theorem part3_384_64 : rowSet d3 e3 y3 384 64 := splitTest (a:=32) (b:=32) part3_384_32 part3_416_32
theorem part3_448_32 : rowSet d3 e3 y3 448 32 := by decide +kernel
theorem part3_480_32 : rowSet d3 e3 y3 480 32 := by decide +kernel
theorem part3_448_64 : rowSet d3 e3 y3 448 64 := splitTest (a:=32) (b:=32) part3_448_32 part3_480_32
theorem part3_384_128 : rowSet d3 e3 y3 384 128 := splitTest (a:=64) (b:=64) part3_384_64 part3_448_64
theorem part3_256_256 : rowSet d3 e3 y3 256 256 := splitTest (a:=128) (b:=128) part3_256_128 part3_384_128
theorem part3_0_512 : rowSet d3 e3 y3 0 512 := splitTest (a:=256) (b:=256) part3_0_256 part3_256_256
theorem part3_512_32 : rowSet d3 e3 y3 512 32 := by decide +kernel
theorem part3_544_32 : rowSet d3 e3 y3 544 32 := by decide +kernel
theorem part3_512_64 : rowSet d3 e3 y3 512 64 := splitTest (a:=32) (b:=32) part3_512_32 part3_544_32
theorem part3_576_32 : rowSet d3 e3 y3 576 32 := by decide +kernel
theorem part3_608_32 : rowSet d3 e3 y3 608 32 := by decide +kernel
theorem part3_576_64 : rowSet d3 e3 y3 576 64 := splitTest (a:=32) (b:=32) part3_576_32 part3_608_32
theorem part3_512_128 : rowSet d3 e3 y3 512 128 := splitTest (a:=64) (b:=64) part3_512_64 part3_576_64
theorem part3_640_32 : rowSet d3 e3 y3 640 32 := by decide +kernel
theorem part3_672_32 : rowSet d3 e3 y3 672 32 := by decide +kernel
theorem part3_640_64 : rowSet d3 e3 y3 640 64 := splitTest (a:=32) (b:=32) part3_640_32 part3_672_32
theorem part3_704_32 : rowSet d3 e3 y3 704 32 := by decide +kernel
theorem part3_736_32 : rowSet d3 e3 y3 736 32 := by decide +kernel
theorem part3_704_64 : rowSet d3 e3 y3 704 64 := splitTest (a:=32) (b:=32) part3_704_32 part3_736_32
theorem part3_640_128 : rowSet d3 e3 y3 640 128 := splitTest (a:=64) (b:=64) part3_640_64 part3_704_64
theorem part3_512_256 : rowSet d3 e3 y3 512 256 := splitTest (a:=128) (b:=128) part3_512_128 part3_640_128
theorem part3_768_32 : rowSet d3 e3 y3 768 32 := by decide +kernel
theorem part3_800_32 : rowSet d3 e3 y3 800 32 := by decide +kernel
theorem part3_768_64 : rowSet d3 e3 y3 768 64 := splitTest (a:=32) (b:=32) part3_768_32 part3_800_32
theorem part3_832_32 : rowSet d3 e3 y3 832 32 := by decide +kernel
theorem part3_864_32 : rowSet d3 e3 y3 864 32 := by decide +kernel
theorem part3_832_64 : rowSet d3 e3 y3 832 64 := splitTest (a:=32) (b:=32) part3_832_32 part3_864_32
theorem part3_768_128 : rowSet d3 e3 y3 768 128 := splitTest (a:=64) (b:=64) part3_768_64 part3_832_64
theorem part3_896_32 : rowSet d3 e3 y3 896 32 := by decide +kernel
theorem part3_928_32 : rowSet d3 e3 y3 928 32 := by decide +kernel
theorem part3_896_64 : rowSet d3 e3 y3 896 64 := splitTest (a:=32) (b:=32) part3_896_32 part3_928_32
theorem part3_960_32 : rowSet d3 e3 y3 960 32 := by decide +kernel
theorem part3_992_32 : rowSet d3 e3 y3 992 32 := by decide +kernel
theorem part3_960_64 : rowSet d3 e3 y3 960 64 := splitTest (a:=32) (b:=32) part3_960_32 part3_992_32
theorem part3_896_128 : rowSet d3 e3 y3 896 128 := splitTest (a:=64) (b:=64) part3_896_64 part3_960_64
theorem part3_768_256 : rowSet d3 e3 y3 768 256 := splitTest (a:=128) (b:=128) part3_768_128 part3_896_128
theorem part3_512_512 : rowSet d3 e3 y3 512 512 := splitTest (a:=256) (b:=256) part3_512_256 part3_768_256
theorem part3_0_1024 : rowSet d3 e3 y3 0 1024 := splitTest (a:=512) (b:=512) part3_0_512 part3_512_512
#print axioms part3_0_1024
end G30
