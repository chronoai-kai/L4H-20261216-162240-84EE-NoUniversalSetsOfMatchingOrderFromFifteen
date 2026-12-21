import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SevenSites

private def oneChange (a b c d : Bool) : Bool :=
  !(((a != b) && (b != c)) || ((a != b) && (c != d)) || ((b != c) && (c != d)))

private theorem packet_from_gaps (p q r s t u : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
    let a := p * t - q * s
    let b := p * (t + u) - (q + r) * s
    let c := (p + q) * u - r * (s + t)
    let d := q * u - r * t
    oneChange (decide (0 < a)) (decide (0 < b))
      (decide (0 < c)) (decide (0 < d)) = true := by
  let a := p * t - q * s
  let b := p * (t + u) - (q + r) * s
  let c := (p + q) * u - r * (s + t)
  let d := q * u - r * t
  change oneChange (decide (0 < a)) (decide (0 < b))
    (decide (0 < c)) (decide (0 < d)) = true
  have qb : q * b = (q + r) * a + p * d := by dsimp [a,b,d]; ring
  have qc : q * c = r * a + (p + q) * d := by dsimp [a,c,d]; ring
  have compare_d : (q + r) * c - r * b = (p + q + r) * d := by
    dsimp [b,c,d]
    ring
  have q_r : 0 < q + r := add_pos hq hr
  have p_q : 0 < p + q := add_pos hp hq
  have total : 0 < p + q + r := add_pos p_q hr
  by_cases pa : 0 < a <;> by_cases pd : 0 < d
  · have pb := (mul_pos_iff_of_pos_left hq).1 (qb.symm ▸
        add_pos (mul_pos q_r pa) (mul_pos hp pd))
    have pc := (mul_pos_iff_of_pos_left hq).1 (qc.symm ▸
        add_pos (mul_pos hr pa) (mul_pos p_q pd))
    simp [pa,pb,pc,pd,oneChange]
  · by_cases pb : 0 < b
    · by_cases pc : 0 < c <;> simp [pa,pb,pc,pd,oneChange]
    · have pc : ¬ 0 < c := by
        intro cpos
        have nonpos := mul_nonpos_of_nonneg_of_nonpos total.le (le_of_not_gt pd)
        have leftpos := mul_pos q_r cpos
        have rightnonpos := mul_nonpos_of_nonneg_of_nonpos hr.le (le_of_not_gt pb)
        linarith only [compare_d, nonpos, leftpos, rightnonpos]
      simp [pa,pb,pc,pd,oneChange]
  · by_cases pb : 0 < b
    · have pc : 0 < c := by
        by_contra! cnonpos
        have positive := mul_pos total pd
        have leftnonpos := mul_nonpos_of_nonneg_of_nonpos q_r.le cnonpos
        have rightpos := mul_pos hr pb
        linarith only [compare_d, positive, leftnonpos, rightpos]
      simp [pa,pb,pc,pd,oneChange]
    · by_cases pc : 0 < c <;> simp [pa,pb,pc,pd,oneChange]
  · have pb : ¬ 0 < b := by
      intro bpos
      have positive := mul_pos hq bpos
      have first := mul_nonpos_of_nonneg_of_nonpos q_r.le (le_of_not_gt pa)
      have second := mul_nonpos_of_nonneg_of_nonpos hp.le (le_of_not_gt pd)
      linarith only [qb, positive, first, second]
    have pc : ¬ 0 < c := by
      intro cpos
      have positive := mul_pos hq cpos
      have first := mul_nonpos_of_nonneg_of_nonpos hr.le (le_of_not_gt pa)
      have second := mul_nonpos_of_nonneg_of_nonpos p_q.le (le_of_not_gt pd)
      linarith only [qc, positive, first, second]
    simp [pa,pb,pc,pd,oneChange]

def signedArea (a b c : ℝ × ℝ) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (c.1 - a.1) * (b.2 - a.2)

noncomputable def radialChart (a : ℝ × ℝ) : ℝ × ℝ := (a.2 / a.1, a.1⁻¹)

theorem signedArea_radialChart (a b c : ℝ × ℝ)
    (ha : 0 < a.1) (hb : 0 < b.1) (hc : 0 < c.1) :
    signedArea a b c = a.1 * b.1 * c.1 *
      signedArea (radialChart a) (radialChart b) (radialChart c) := by
  unfold signedArea radialChart
  dsimp only
  field_simp [ha.ne', hb.ne', hc.ne']
  ring

private theorem chart_packet (a b c d : ℝ × ℝ)
    (ab : a.1 < b.1) (bc : b.1 < c.1) (cd : c.1 < d.1) :
    oneChange (decide (0 < signedArea a b c)) (decide (0 < signedArea a b d))
      (decide (0 < signedArea a c d)) (decide (0 < signedArea b c d)) = true := by
  have packet := packet_from_gaps (b.1 - a.1) (c.1 - b.1) (d.1 - c.1)
    (b.2 - a.2) (c.2 - b.2) (d.2 - c.2) (sub_pos.mpr ab) (sub_pos.mpr bc) (sub_pos.mpr cd)
  dsimp only at packet
  have abc : signedArea a b c =
      (b.1 - a.1) * (c.2 - b.2) - (c.1 - b.1) * (b.2 - a.2) := by
    unfold signedArea
    ring
  have abd : signedArea a b d =
      (b.1 - a.1) * ((c.2 - b.2) + (d.2 - c.2)) -
        ((c.1 - b.1) + (d.1 - c.1)) * (b.2 - a.2) := by
    unfold signedArea
    ring
  have acd : signedArea a c d =
      ((b.1 - a.1) + (c.1 - b.1)) * (d.2 - c.2) -
        (d.1 - c.1) * ((b.2 - a.2) + (c.2 - b.2)) := by
    unfold signedArea
    ring
  have bcd : signedArea b c d =
      (c.1 - b.1) * (d.2 - c.2) - (d.1 - c.1) * (c.2 - b.2) := by
    unfold signedArea
    ring
  rw [abc, abd, acd, bcd]
  exact packet

private theorem positive_in_chart (a b c : ℝ × ℝ)
    (ha : 0 < a.1) (hb : 0 < b.1) (hc : 0 < c.1) :
    0 < signedArea a b c ↔ 0 < signedArea (radialChart a) (radialChart b) (radialChart c) := by
  rw [signedArea_radialChart a b c ha hb hc]
  exact mul_pos_iff_of_pos_left (mul_pos (mul_pos ha hb) hc)

/-- For four points ordered by slope in the open right half-plane, the
ordered signs on their four triples change at most once. -/
theorem one_change_radial_packet (a b c d : ℝ × ℝ)
    (ha : 0 < a.1) (hb : 0 < b.1) (hc : 0 < c.1) (hd : 0 < d.1)
    (ab : a.2 / a.1 < b.2 / b.1) (bc : b.2 / b.1 < c.2 / c.1)
    (cd : c.2 / c.1 < d.2 / d.1) :
    oneChange (decide (0 < signedArea a b c)) (decide (0 < signedArea a b d))
      (decide (0 < signedArea a c d)) (decide (0 < signedArea b c d)) = true := by
  simp only [positive_in_chart a b c ha hb hc, positive_in_chart a b d ha hb hd,
    positive_in_chart a c d ha hc hd, positive_in_chart b c d hb hc hd]
  exact chart_packet (radialChart a) (radialChart b) (radialChart c) (radialChart d) ab bc cd

end SevenSites

#print axioms SevenSites.one_change_radial_packet
