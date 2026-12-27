import Data30
namespace G30
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
theorem part0_0_32 : rowSet d0 e0 y0 0 32 := by decide +kernel
theorem part0_32_32 : rowSet d0 e0 y0 32 32 := by decide +kernel
theorem part0_0_64 : rowSet d0 e0 y0 0 64 := splitTest (a:=32) (b:=32) part0_0_32 part0_32_32
theorem part0_64_32 : rowSet d0 e0 y0 64 32 := by decide +kernel
theorem part0_96_32 : rowSet d0 e0 y0 96 32 := by decide +kernel
theorem part0_64_64 : rowSet d0 e0 y0 64 64 := splitTest (a:=32) (b:=32) part0_64_32 part0_96_32
theorem part0_0_128 : rowSet d0 e0 y0 0 128 := splitTest (a:=64) (b:=64) part0_0_64 part0_64_64
theorem part0_128_32 : rowSet d0 e0 y0 128 32 := by decide +kernel
theorem part0_160_32 : rowSet d0 e0 y0 160 32 := by decide +kernel
theorem part0_128_64 : rowSet d0 e0 y0 128 64 := splitTest (a:=32) (b:=32) part0_128_32 part0_160_32
theorem part0_192_32 : rowSet d0 e0 y0 192 32 := by decide +kernel
theorem part0_224_32 : rowSet d0 e0 y0 224 32 := by decide +kernel
theorem part0_192_64 : rowSet d0 e0 y0 192 64 := splitTest (a:=32) (b:=32) part0_192_32 part0_224_32
theorem part0_128_128 : rowSet d0 e0 y0 128 128 := splitTest (a:=64) (b:=64) part0_128_64 part0_192_64
theorem part0_0_256 : rowSet d0 e0 y0 0 256 := splitTest (a:=128) (b:=128) part0_0_128 part0_128_128
theorem part0_256_32 : rowSet d0 e0 y0 256 32 := by decide +kernel
theorem part0_288_32 : rowSet d0 e0 y0 288 32 := by decide +kernel
theorem part0_256_64 : rowSet d0 e0 y0 256 64 := splitTest (a:=32) (b:=32) part0_256_32 part0_288_32
theorem part0_320_32 : rowSet d0 e0 y0 320 32 := by decide +kernel
theorem part0_352_32 : rowSet d0 e0 y0 352 32 := by decide +kernel
theorem part0_320_64 : rowSet d0 e0 y0 320 64 := splitTest (a:=32) (b:=32) part0_320_32 part0_352_32
theorem part0_256_128 : rowSet d0 e0 y0 256 128 := splitTest (a:=64) (b:=64) part0_256_64 part0_320_64
theorem part0_384_32 : rowSet d0 e0 y0 384 32 := by decide +kernel
theorem part0_416_32 : rowSet d0 e0 y0 416 32 := by decide +kernel
theorem part0_384_64 : rowSet d0 e0 y0 384 64 := splitTest (a:=32) (b:=32) part0_384_32 part0_416_32
theorem part0_448_32 : rowSet d0 e0 y0 448 32 := by decide +kernel
theorem part0_480_32 : rowSet d0 e0 y0 480 32 := by decide +kernel
theorem part0_448_64 : rowSet d0 e0 y0 448 64 := splitTest (a:=32) (b:=32) part0_448_32 part0_480_32
theorem part0_384_128 : rowSet d0 e0 y0 384 128 := splitTest (a:=64) (b:=64) part0_384_64 part0_448_64
theorem part0_256_256 : rowSet d0 e0 y0 256 256 := splitTest (a:=128) (b:=128) part0_256_128 part0_384_128
theorem part0_0_512 : rowSet d0 e0 y0 0 512 := splitTest (a:=256) (b:=256) part0_0_256 part0_256_256
theorem part0_512_32 : rowSet d0 e0 y0 512 32 := by decide +kernel
theorem part0_544_32 : rowSet d0 e0 y0 544 32 := by decide +kernel
theorem part0_512_64 : rowSet d0 e0 y0 512 64 := splitTest (a:=32) (b:=32) part0_512_32 part0_544_32
theorem part0_576_32 : rowSet d0 e0 y0 576 32 := by decide +kernel
theorem part0_608_32 : rowSet d0 e0 y0 608 32 := by decide +kernel
theorem part0_576_64 : rowSet d0 e0 y0 576 64 := splitTest (a:=32) (b:=32) part0_576_32 part0_608_32
theorem part0_512_128 : rowSet d0 e0 y0 512 128 := splitTest (a:=64) (b:=64) part0_512_64 part0_576_64
theorem part0_640_32 : rowSet d0 e0 y0 640 32 := by decide +kernel
theorem part0_672_32 : rowSet d0 e0 y0 672 32 := by decide +kernel
theorem part0_640_64 : rowSet d0 e0 y0 640 64 := splitTest (a:=32) (b:=32) part0_640_32 part0_672_32
theorem part0_704_32 : rowSet d0 e0 y0 704 32 := by decide +kernel
theorem part0_736_32 : rowSet d0 e0 y0 736 32 := by decide +kernel
theorem part0_704_64 : rowSet d0 e0 y0 704 64 := splitTest (a:=32) (b:=32) part0_704_32 part0_736_32
theorem part0_640_128 : rowSet d0 e0 y0 640 128 := splitTest (a:=64) (b:=64) part0_640_64 part0_704_64
theorem part0_512_256 : rowSet d0 e0 y0 512 256 := splitTest (a:=128) (b:=128) part0_512_128 part0_640_128
theorem part0_768_32 : rowSet d0 e0 y0 768 32 := by decide +kernel
theorem part0_800_32 : rowSet d0 e0 y0 800 32 := by decide +kernel
theorem part0_768_64 : rowSet d0 e0 y0 768 64 := splitTest (a:=32) (b:=32) part0_768_32 part0_800_32
theorem part0_832_32 : rowSet d0 e0 y0 832 32 := by decide +kernel
theorem part0_864_32 : rowSet d0 e0 y0 864 32 := by decide +kernel
theorem part0_832_64 : rowSet d0 e0 y0 832 64 := splitTest (a:=32) (b:=32) part0_832_32 part0_864_32
theorem part0_768_128 : rowSet d0 e0 y0 768 128 := splitTest (a:=64) (b:=64) part0_768_64 part0_832_64
theorem part0_896_32 : rowSet d0 e0 y0 896 32 := by decide +kernel
theorem part0_928_32 : rowSet d0 e0 y0 928 32 := by decide +kernel
theorem part0_896_64 : rowSet d0 e0 y0 896 64 := splitTest (a:=32) (b:=32) part0_896_32 part0_928_32
theorem part0_960_32 : rowSet d0 e0 y0 960 32 := by decide +kernel
theorem part0_992_32 : rowSet d0 e0 y0 992 32 := by decide +kernel
theorem part0_960_64 : rowSet d0 e0 y0 960 64 := splitTest (a:=32) (b:=32) part0_960_32 part0_992_32
theorem part0_896_128 : rowSet d0 e0 y0 896 128 := splitTest (a:=64) (b:=64) part0_896_64 part0_960_64
theorem part0_768_256 : rowSet d0 e0 y0 768 256 := splitTest (a:=128) (b:=128) part0_768_128 part0_896_128
theorem part0_512_512 : rowSet d0 e0 y0 512 512 := splitTest (a:=256) (b:=256) part0_512_256 part0_768_256
theorem part0_0_1024 : rowSet d0 e0 y0 0 1024 := splitTest (a:=512) (b:=512) part0_0_512 part0_512_512
#print axioms part0_0_1024
end G30
