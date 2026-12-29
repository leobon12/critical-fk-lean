import CriticalFK.P1257Units
import CriticalFK.P1257Address

/-! P1257: `P508.Gap5` with the central start of P1259 and an ARBITRARY pair of families of drawings of the
critical disks, one for each boundary colour (`true` = red). The drawings enter through five
properties only: `Drawing`, `RecurrenceFor`, `SameBad`, `BadTimeFor` (p. 178), and `Carries`, the comparison
with the original sphere. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1257
open I01 S19 F14

theorem Joins.mono {g : SegmentGeometry ST1.Sphere ℕ} {L L' : ℝ} (h : Joins g L) (hL : L ≤ L') :
    Joins g L' :=
  ⟨h.1, h.2.1, h.2.2.1, fun u hu v hv huv => (h.2.2.2.1 u hu v hv huv).trans hL,
    fun j u v hj hu hv => (h.2.2.2.2 j u v hj hu hv).trans (by linarith)⟩

/-- The original vertex which represents the trunk of `z` at the time `t`. -/
def site {n : ℕ} (s : ST1.Sample (ST4.size n)) (z : EmbeddedCode (ST1.representative s.1))
    (t : ℝ) : FiniteDart n := siteDart n (blueRepresentative s ((originalTrunk s z).curve t))

/-- **Comparison of the drawing with the original sphere** (L10.7 and p. 178), sample by sample:
if all original degrees are at most `L`, then unit steps cost `O(L)` in the drawing, and primal
distances on the original trunk are at most those of the drawing, up to `O(L)`. The colour of the
drawing is the colour of the embedded disk. The price `ell` follows the degrees: an edge which is no
primal edge costs at most `4 L + 10 ≤ 14 L` in the original sphere (`P1257.side_edge_cost`). -/
def Carries (G : Bool → ℝ → Geometry) (D₀ : ℝ) : Prop :=
  ∀ (n : ℕ) (s : ST1.Sample (ST4.size n)) (z : EmbeddedCode (ST1.representative s.1)) (q : ℕ)
    (y : S03.Disk q × (ℕ → Bool)) (L : ℝ), P1253.Good z → 0 < z.1.perimeter →
    diskCode y.1 y.2 = z.1 → 1 ≤ L → DegreeBound s.1 L →
    let g := G (!z.2.blue) (14 * L) q y
    Joins g (D₀ * L) ∧ ∀ u ∈ Icc 0 (originalTrunk s z).lifetime,
      ∀ v ∈ Icc 0 (originalTrunk s z).lifetime,
        segmentBudget q * u ∈ Icc 0 g.lifetime ∧ segmentBudget q * v ∈ Icc 0 g.lifetime ∧
        primalDistance s (site s z u) (site s z v) ≤
          g.distance (g.blue (segmentBudget q * u)) (g.blue (segmentBudget q * v)) + D₀ * L

/-- The event of `P508.Gap5` for the central start. -/
def sphereFailure (n : ℕ) (β C : ℝ) : Set (I01.FiniteSample n) :=
  {x | ∃ i : Fin (P1259.sphereTrunks x).length,
    ∃ u ∈ Icc 0 (P1259.sphereTrunks x)[i].lifetime, ∃ v ∈ Icc 0 (P1259.sphereTrunks x)[i].lifetime,
      C * b n * Real.exp (-β * (P1259.sphereTrunks x)[i].band) <
        primalDistance x.1 (siteDart n (blueRepresentative x.1 ((P1259.sphereTrunks x)[i].curve u)))
          (siteDart n (blueRepresentative x.1 ((P1259.sphereTrunks x)[i].curve v)))}

/-! ### The bad codes -/

/-- `LongTrunk` as a set of codes. -/
def LongCode (G : Geometry) (K L P : ℝ) : Set DiskCode :=
  {d | ∃ (k : ℕ) (a : List ℕ) (q : ℕ) (y : S03.Disk q × (ℕ → Bool)),
    codeAt a d = some (diskCode y.1 y.2) ∧ Reached P k (codeLine d a) ∧ Joins (G q y) L ∧
    ∃ u ∈ Icc 0 (G q y).lifetime, ∃ v ∈ Icc 0 (G q y).lifetime,
      K * S18.scale A P * Real.exp (-(k:ℝ)/16) <
        (G q y).distance ((G q y).blue u) ((G q y).blue v)}

/-- Some reached node is not the code of a disk with a tape. -/
def OffCode (P : ℝ) : Set DiskCode :=
  {d | ∃ (k : ℕ) (a : List ℕ) (e : DiskCode), codeAt a d = some e ∧ Reached P k (codeLine d a) ∧
    ∀ (q : ℕ) (y : S03.Disk q × (ℕ → Bool)), diskCode y.1 y.2 ≠ e}

theorem off_null (P : ℝ) {p : ℕ} (hp : 0 < p) :
    diskLaw p {x | diskCode x.1 x.2 ∈ OffCode P} = 0 := by
  refine measure_mono_null (t := ⋃ k : ℕ, {x | ∃ a c, codeAt a (diskCode x.1 x.2) = some c ∧
      Reached P k (codeLine (diskCode x.1 x.2) a) ∧
      c ∈ {e | ∀ (q : ℕ) (y : S03.Disk q × (ℕ → Bool)), diskCode y.1 y.2 ≠ e}}) ?_ ?_
  · rintro x ⟨k, a, e, h1, h2, h3⟩
    exact mem_iUnion.2 ⟨k, a, e, h1, h2, h3⟩
  · refine measure_iUnion_null fun k => le_antisymm ?_ zero_le
    refine (node_union hp _ 0 fun q _ => ?_).trans (by simp)
    refine (measure_mono_null (t := ∅) ?_ measure_empty).le
    intro x hx
    exact hx q x rfl

def BadRoot (G : Bool → Geometry) (K : Bool → ℝ) (L P : ℝ) : Set DiskCode :=
  CrossCode P ∪ OffCode P ∪ (LongCode (G true) (K true) L P ∪ LongCode (G false) (K false) L P)

/-! ### One good sample -/

theorem good_sample {G : Bool → ℝ → Geometry} {D₀ : ℝ} (hC : Carries G D₀) {n : ℕ}
    (x : I01.FiniteSample n) {L Λ P : ℝ} {K : Bool → ℝ} (hL : 1 ≤ L) (hdeg : DegreeBound x.1.1 L)
    (hΛ : D₀ * L ≤ Λ) (hP : 0 < P) (hgood : ∀ j, rootCode j x.1.1 x.2 ∉ BadRoot (fun red => G red (14 * L)) K Λ P)
    {z} (hz : z ∈ P1259.sphereBalancedCodes x) {u v : ℝ}
    (hu : u ∈ Icc 0 (originalTrunk x.1 z).lifetime)
    (hv : v ∈ Icc 0 (originalTrunk x.1 z).lifetime) :
    ∃ (red : Bool) (k : ℕ), InPerimeterBand P k z.1.perimeter ∧
      primalDistance x.1 (site x.1 z u) (site x.1 z v) ≤
        K red * S18.scale A P * Real.exp (-(k:ℝ)/16) + Λ := by
  obtain ⟨hg, hq, j, a, ha⟩ := sphere_address x hz
  have hb := hgood j
  simp only [BadRoot, mem_union, not_or] at hb
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hb
  have hqP : (z.1.perimeter : ℝ) ≤ P := by
    by_contra hc; exact h1 ⟨a, _, ha, not_le.1 hc⟩
  obtain ⟨k, hk⟩ := band_in hq hP hqP
  have hr := reached_of hP.le h1 ha hk
  obtain ⟨q, y, hy⟩ : ∃ (q : ℕ) (y : S03.Disk q × (ℕ → Bool)), diskCode y.1 y.2 = z.1 := by
    by_contra hc
    push Not at hc
    exact h2 ⟨k, a, _, ha, hr, hc⟩
  obtain ⟨hj, hd⟩ := hC n x.1 z q y L hg hq hy hL hdeg
  obtain ⟨hu', hv', hd⟩ := hd u hu v hv
  refine ⟨!z.2.blue, k, hk, hd.trans (add_le_add ?_ hΛ)⟩
  by_contra hc
  have hbad : rootCode j x.1.1 x.2 ∈ LongCode (G (!z.2.blue) (14 * L)) (K (!z.2.blue)) Λ P :=
    ⟨k, a, q, y, by rw [hy]; exact ha, hr, hj.mono hΛ, _, hu', _, hv', not_le.1 hc⟩
  cases h : (!z.2.blue) <;> rw [h] at hbad
  · exact h4 hbad
  · exact h3 hbad

end CriticalFK.P1257
