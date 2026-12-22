import Target
import Mathlib.Tactic

namespace UniversalSets

def orient (a b c : Pt45) : ℝ :=
  (b 0-a 0)*(c 1-a 1) - (b 1-a 1)*(c 0-a 0)

private theorem zero_parameter {u v : ℝ} (opposite : u*v < 0) :
    u-v ≠ 0 ∧ 0 < u/(u-v) ∧ u/(u-v) < 1 := by
  rcases mul_neg_iff.mp opposite with ⟨uPositive, vNegative⟩ | ⟨uNegative, vPositive⟩
  · have diff : 0 < u-v := by linarith
    exact ⟨diff.ne', div_pos uPositive diff, (div_lt_iff₀ diff).2 (by linarith)⟩
  · have diff : u-v < 0 := by linarith
    exact ⟨diff.ne, div_pos_of_neg_of_neg uNegative diff, (div_lt_iff_of_neg diff).2 (by linarith)⟩

/-- Mutual strict opposite-side tests force a point on both segments. -/
theorem segments_cross_of_opposite_signs {a b c d : Pt45}
    (acrossAB : orient a b c * orient a b d < 0)
    (acrossCD : orient c d a * orient c d b < 0) :
    ∃ w, w ∈ segment ℝ a b ∧ w ∈ segment ℝ c d := by
  have ⟨cdNonzero, cdPos, cdOne⟩ := zero_parameter acrossAB
  have ⟨abNonzero, abPos, abOne⟩ := zero_parameter acrossCD
  let s := orient a b c / (orient a b c - orient a b d)
  let t := orient c d a / (orient c d a - orient c d b)
  have equal : AffineMap.lineMap a b t = AffineMap.lineMap c d s := by
    apply PiLp.ext
    intro i
    fin_cases i <;>
      simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
      dsimp [s,t] <;> field_simp <;> simp only [orient] <;> ring
  refine ⟨AffineMap.lineMap a b t, lineMap_mem_segment ℝ a b ⟨abPos.le, abOne.le⟩, ?_⟩
  rw [equal]
  exact lineMap_mem_segment ℝ c d ⟨cdPos.le, cdOne.le⟩

private theorem orient_cyclic (a b c : Pt45) : orient a b c = orient b c a := by
  unfold orient
  ring

private theorem orient_swap (a b c : Pt45) : orient a c b = -orient a b c := by
  unfold orient
  ring

/-- True when an even number of the four triangle turns are positive. -/
def evenTurnSigns (a b c d : Bool) : Bool :=
  !Bool.xor (Bool.xor a b) (Bool.xor c d)

private theorem even_sign_pairs (a b c d : Bool) (even : evenTurnSigns a b c d = true) :
    (a ≠ b ∧ c ≠ d) ∨ (a = c ∧ b = d) ∨ (a ≠ d ∧ b ≠ c) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [evenTurnSigns, Bool.xor]

private theorem product_sign {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    ((decide (0 < x) ≠ decide (0 < y)) → x*y < 0) ∧
    ((decide (0 < x) = decide (0 < y)) → 0 < x*y) := by
  rcases lt_or_gt_of_ne hx with xn | xp <;> rcases lt_or_gt_of_ne hy with yn | yp
  · simp [not_lt_of_gt xn, not_lt_of_gt yn, mul_pos_of_neg_of_neg xn yn]
  · simp [not_lt_of_gt xn, yp, mul_neg_of_neg_of_pos xn yp]
  · simp [xp, not_lt_of_gt yn, mul_neg_of_pos_of_neg xp yn]
  · simp [xp, yp, mul_pos xp yp]

def segmentsMeet (a b c d : Pt45) : Prop :=
  ∃ x, x ∈ segment ℝ a b ∧ x ∈ segment ℝ c d

/-- For any four sites with nonzero triangle determinants, an even number
of positive turns in lexicographic triple order forces some disjoint
pair of their three segment pairings to cross. -/
theorem crossing_of_even_turns {a b c d : Pt45}
    (abc : orient a b c ≠ 0) (abd : orient a b d ≠ 0)
    (acd : orient a c d ≠ 0) (bcd : orient b c d ≠ 0)
    (even : evenTurnSigns (decide (0 < orient a b c)) (decide (0 < orient a b d))
      (decide (0 < orient a c d)) (decide (0 < orient b c d)) = true) :
    segmentsMeet a b c d ∨ segmentsMeet a c b d ∨ segmentsMeet a d b c := by
  rcases even_sign_pairs _ _ _ _ even with first | second | third
  · left
    apply segments_cross_of_opposite_signs
    · exact (product_sign abc abd).1 first.1
    · rw [← orient_cyclic a c d, ← orient_cyclic b c d]
      exact (product_sign acd bcd).1 first.2
  · right; left
    apply segments_cross_of_opposite_signs
    · rw [orient_swap a b c, neg_mul]
      exact neg_neg_of_pos ((product_sign abc acd).2 second.1)
    · rw [← orient_cyclic a b d, orient_swap b c d, mul_neg]
      exact neg_neg_of_pos ((product_sign abd bcd).2 second.2)
  · right; right
    apply segments_cross_of_opposite_signs
    · rw [orient_swap a b d, orient_swap a c d, neg_mul_neg]
      exact (product_sign abd acd).1 third.2
    · rw [← orient_cyclic a b c]
      exact (product_sign abc bcd).1 third.1

/-- A positive triangle in radial order contributes a crossing with the pivot. -/
theorem radial_triangle_crossing {p a b c : Pt45}
    (pab : 0 < orient p a b) (pac : 0 < orient p a c)
    (pbc : 0 < orient p b c) (abc : 0 < orient a b c) :
    segmentsMeet p b a c := by
  apply segments_cross_of_opposite_signs
  · rw [orient_swap p a b]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos pab) pbc
  · rw [← orient_cyclic p a c, orient_swap a b c]
    exact mul_neg_of_pos_of_neg pac (neg_neg_of_pos abc)

end UniversalSets

#print axioms UniversalSets.crossing_of_even_turns
#print axioms UniversalSets.radial_triangle_crossing
