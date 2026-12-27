import Tab5
namespace F5
theorem splitTest {D : Bucket} {G : Bins} {i a b : ℕ}
    (l : rowSet D G i a) (r : rowSet D G (i+a) b) : rowSet D G i (a+b) := by
  simp only [rowSet,List.all_eq_true,List.mem_range] at *
  intro j mj
  by_cases h : j<a
  · exact l j h
  have z := r (j-a) (by omega)
  rwa [show i+a+(j-a)=i+j by omega] at z
end F5
