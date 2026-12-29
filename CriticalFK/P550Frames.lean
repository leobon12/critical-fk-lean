import CriticalFK.I01DefsChartCompiler
import CriticalFK.S12DefsWitnesses

/-! A finite, explicit certificate for semantic coordinate independence.
The certificate concerns actual realizations of the same code, including
their discrepancies; formal ambient coordinates alone do not suffice. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P550
open I01 S12

structure ChartPoint (c : FiniteChartCode) where
  sample : PalmSample
  scale : ℝ
  marks : MosaicMarks
  realized : c.Realized sample scale marks

def ChartPoint.coordinates {c : FiniteChartCode} (z : ChartPoint c) :=
  chartCoordinates c.key z.sample z.scale z.marks

/-- A base realization and separate nonzero integer changes of every first
and discrepancy coordinate. The changes need not have size one. -/
def HasCoordinateFrame (c : FiniteChartCode) : Prop :=
  ∃ z : ChartPoint c,
    (∀ i : Fin c.key.schema.first.length,
      ∃ w : ChartPoint c, ∃ n : ℤ, n ≠ 0 ∧
        w.coordinates.Y = z.coordinates.Y + Pi.single i n ∧
        w.coordinates.e = z.coordinates.e) ∧
    (∀ i : Fin c.key.schema.chunks,
      ∃ w : ChartPoint c, ∃ n : ℤ, n ≠ 0 ∧
        w.coordinates.Y = z.coordinates.Y ∧
        w.coordinates.e = z.coordinates.e + Pi.single i n)

lemma linear_eq_of_single {d : ℕ} (f g : F07.IntVec d →ₗ[ℤ] ℤ)
    (h : ∀ i, f (Pi.single i 1) = g (Pi.single i 1)) : f = g := by
  apply LinearMap.ext
  intro v
  have hv : v = ∑ i : Fin d, v i • Pi.single i (1 : ℤ) := by
    ext i
    simp [Pi.single_apply]
  rw [hv, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_smul, h i]

lemma linear_single_mul {d : ℕ} (f : F07.IntVec d →ₗ[ℤ] ℤ)
    (i : Fin d) (n : ℤ) : f (Pi.single i n) = n * f (Pi.single i 1) := by
  have h : (Pi.single i n : F07.IntVec d) = n • Pi.single i (1 : ℤ) := by
    ext j
    by_cases hj : j = i <;> simp [hj]
  rw [h, map_smul]
  rfl

theorem independent_of_frame (c : FiniteChartCode) (hc : HasCoordinateFrame c) :
    c.Independent := by
  obtain ⟨z, hY, he⟩ := hc
  intro a b hab
  have H (w : ChartPoint c) :
      a.compile.eval w.coordinates.Y w.coordinates.e =
        b.compile.eval w.coordinates.Y w.coordinates.e := by
    simpa only [compile_eval, ChartPoint.coordinates] using
      hab w.sample w.scale w.marks w.realized
  have hfirst : a.compile.first = b.compile.first := by
    apply linear_eq_of_single
    intro i
    obtain ⟨w, n, hn, hwY, hwe⟩ := hY i
    have hw := H w
    have hz := H z
    rw [hwY, hwe] at hw
    simp only [IntegerRow.eval, map_add] at hw hz
    rw [linear_single_mul a.compile.first i n,
      linear_single_mul b.compile.first i n] at hw
    have hm : n * a.compile.first (Pi.single i 1) =
        n * b.compile.first (Pi.single i 1) := by omega
    exact (mul_left_cancel₀ hn) hm
  have hdiscrepancy : a.compile.discrepancy = b.compile.discrepancy := by
    apply linear_eq_of_single
    intro i
    obtain ⟨w, n, hn, hwY, hwe⟩ := he i
    have hw := H w
    have hz := H z
    rw [hwY, hwe] at hw
    simp only [IntegerRow.eval, map_add] at hw hz
    rw [linear_single_mul a.compile.discrepancy i n,
      linear_single_mul b.compile.discrepancy i n] at hw
    have hm : n * a.compile.discrepancy (Pi.single i 1) =
        n * b.compile.discrepancy (Pi.single i 1) := by omega
    exact (mul_left_cancel₀ hn) hm
  have hconstant : a.compile.constant = b.compile.constant := by
    have hz := H z
    simp only [IntegerRow.eval, hfirst, hdiscrepancy] at hz
    omega
  cases ha : a.compile
  cases hb : b.compile
  simp_all only

#print axioms independent_of_frame

end CriticalFK.P550
