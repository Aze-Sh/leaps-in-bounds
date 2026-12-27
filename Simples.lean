import Exterior339
open Finset F5
namespace Span
theorem submit {n t} {H D L U Y I : Bucket} (h : HOK n H D [])
    (e : Quick.Exhausts D L) (s : Tall.Small Y) (p : exactList L U Y I)
    (a : Ribbon.Thin D Y t) (b : ∀ v ∈ U, BoundIf D (30-n) t v) : Limit n t H :=
  exclude h (branch e (represented s p) a b)

theorem submitDirect {n t} {H D Y : Bucket} (h : HOK n H D [])
    (e : Quick.Exhausts D Y) (a : Ribbon.Thin D Y t) : Limit n t H :=
  exclude h (uncut e a)
end Span
