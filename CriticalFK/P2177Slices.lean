import CriticalFK.P2177Cuts
import CriticalFK.P2137
import CriticalFK.P2137Users
import CriticalFK.P1345Rings

/-! P2177, part 3: limits of the outer lengths of a slice at one good sample: the perimeter of the picked child (of the central ring) times the fraction between its cuts. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2177
open S08 I01 P1153 P1374 P966
open P2036 (nd)
open P1995 (TreeName Picks)
open P1481 (FaceLike)
open P594 (perimOf)

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω} {u : MosaicMarks}

/-- Lengths of a run between two fractions. -/
theorem count_limit {O : ℕ → ℕ} {P : ℕ → ℝ} {ρ c d : ℝ} (hP : Tendsto P atTop atTop) (hO : Tendsto (fun j => (O j : ℝ) / P j) atTop (𝓝 ρ)) (hρ : 0 ≤ ρ) (h0 : 0 ≤ c) (h1 : c ≤ d) :
    Tendsto (fun j => ((⌊(O j : ℝ) * d⌋₊ - ⌊(O j : ℝ) * c⌋₊ : ℕ) : ℝ) / P j) atTop (𝓝 (ρ * (d - c))) := by
  have key : ∀ a : ℝ, 0 ≤ a → Tendsto (fun j => (⌊(O j : ℝ) * a⌋₊ : ℝ) / P j) atTop (𝓝 (ρ * a)) := fun a ha => by
    have := P1311.floor_limit (y := fun j => (O j : ℝ) * a) hP ((hO.mul_const a).congr fun j => by ring)
    rwa [max_eq_left (mul_nonneg hρ ha)] at this
  have := P1311.natsub_limit hP (key d (h0.trans h1)) (key c h0)
  rwa [max_eq_left (by nlinarith [mul_le_mul_of_nonneg_left h1 hρ]), ← mul_sub] at this

/-- The outer row of a request is the outer count of its piece. -/
theorem outer_row {y : PalmSample} {P : ℝ} {k : SlotChartKey} {i : ℕ} {r : MosaicRequest} (hr : (mosaicRequests k.requests)[i]? = some r) (h : r.isChunk = true) :
    (slotRowValue k y P u (.outer (chunkRank (mosaicRequests k.requests) i))).getD 0 = ((readMosaicPiece y P (mosaicRequests k.requests) u i r).outerCount : ℤ) := by
  simp only [slotRowValue, P1345.piece_rank y P u hr h, Option.map_some, Option.getD_some]

section chart
variable (S : Site x ω u) {c : FiniteChartCode} (hc : ∀ᶠ j in atTop, c.Realized (x.primary.finite j ω) (x.primary.scale j) u)
include S hc

/-- **A slice of a picked child.** -/
theorem chunk_out {i : ℕ} {A b : S12.Address} {ε : ℚ} {t t' : MosaicTime} (hr : (mosaicRequests c.key.requests)[i]? = some (.chunk A ε t t')) (hb : TreeName (surfaceInput x ω) A b)
    {D : K13.Data} {V : S12.Address → K13.Visit} (T : P2067.Toured (surfaceInput x ω) D V) {n : ℕ} (hn : Picks (surfaceInput x ω) b true ε (u.2[i]?.getD 0) n) :
    Tendsto (fun j => (((slotRowValue c.key (x.primary.finite j ω) (x.primary.scale j) u (.outer (chunkRank (mosaicRequests c.key.requests) i))).getD 0 : ℤ) : ℝ) / x.primary.scale j) atTop
      (𝓝 (perimOf ((x.primary.limit ω).tree (P598.kid b n)) * (mosaicTime u t' - mosaicTime u t))) := by
  have hl : P1311.Legal x.primary ω u c.key.requests := hc.mono fun j hj => hj.1.2.1
  have hF : FaceLike (.chunk A ε t t') A ε := .inr ⟨t, t', rfl⟩
  have R := P2137.ready S.fit T
  have hε : 0 < ε := P1311.Positive.asks (b := A) (f := true) hl.positive (List.mem_of_getElem? hr) rfl
  obtain ⟨I, τ, ⟨k, hB⟩, hI, hk⟩ := P2137.pick_step S.fit R hε (fun _ _ => Iff.rfl) hn
  have J := P2137.jump_of_born S.fit R hB
  have run := (P2137.step_run (h := c.key.requests) (i := i) (u := u) S.fit S.seen hF (P2137.follows_name S.fit R A hb) (P2137.node_nd S.fit R b) hI J.1 hk).1
  rw [J.2.1, ← P1860.kid_child] at run
  obtain ⟨j₀, h0⟩ := (hl.at hr).exists
  obtain ⟨-, -, -, -, -, h1⟩ := P2135.chunk_cuts h0
  have hp := P1514.cuts_nonneg (.inl rfl) h0
  refine (count_limit run.scale run.outer run.pos.le hp.1 h1.le).congr' ?_
  filter_upwards [P1867.outer_ends hl hr hF] with j hj
  rw [outer_row hr rfl]
  simp only [MosaicPiece.outerCount, hj.1, hj.2, P1514.cuts, Int.cast_natCast]

/-- **A slice of the central ring.** -/
theorem central_out {i : ℕ} {t t' : MosaicTime} (hr : (mosaicRequests c.key.requests)[i]? = some (.central t t')) :
    Tendsto (fun j => (((slotRowValue c.key (x.primary.finite j ω) (x.primary.scale j) u (.outer (chunkRank (mosaicRequests c.key.requests) i))).getD 0 : ℤ) : ℝ) / x.primary.scale j) atTop
      (𝓝 (perimOf ((x.primary.limit ω).tree []) * (mosaicTime u t' - mosaicTime u t))) := by
  have hl : P1311.Legal x.primary ω u c.key.requests := hc.mono fun j hj => hj.1.2.1
  obtain ⟨run, hB⟩ := P2137.central_run S.seen
  rw [P594.perimeter_eq] at run
  obtain ⟨j₀, h0⟩ := (hl.at hr).exists
  obtain ⟨-, -, -, -, -, h1⟩ := P2135.central_cuts h0
  have hp := P1514.cuts_nonneg (.inr ⟨t, t', rfl⟩) h0
  refine (count_limit run.scale run.outer run.pos.le hp.1 h1.le).congr' ?_
  filter_upwards [hB] with j hj
  rw [outer_row hr rfl, hj]; rfl

end chart
end CriticalFK.P2177
#print axioms CriticalFK.P2177.chunk_out
#print axioms CriticalFK.P2177.central_out
