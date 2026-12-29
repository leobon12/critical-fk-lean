import CriticalFK.P981Samples

/-! Independent geometric obligations for the fork count clock. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P981
open S05 S07 P230 P933

def positiveSpan (d : MarkedD) (g : Geometry) (s t : ℝ≥0) : Set ℕ :=
  {n | n ∈ posi d g ∧ rawT d g n ∈ Ioc s t}

def RegionMatch {z : Split} {c : ℝ} {a : S07.Side} {u : ℝ}
    {w : P474.FieldInput} {t : ℝ≥0} (D : ForkData z c a u w t) (n m : ℕ) : Prop :=
  bornRegion (redirectDisk z a u w) (redirectGeometry z c a u w) (rationalPoint n) =
    D.ch.chart '' bornRegion (childDisk c a u w t D.ch)
      (childGeometry c a u w t D.ch) (rationalPoint m)

/-- Match positive cuts on the closed common prefix, treating the negative
separating cut separately. Use P474.ClockPrefix.raw_values/raw_back on strict
prefixes, P100.raw_iff, and D.pinched/time_eq to identify the clock value t.
P981.signed_control supplies convergence and monotonicity. This is only the
offset at separation; no continuation count is requested. -/
def Gap1 : Prop := S44.Q13_transport → S44.P5_3 →
  ∀ z ∈ F04.positiveQuadrant, ∀ c,
    ∀ a u, 0 < u → u < coordinate a z → ∀ᵐ w ∂signedInputLaw z c,
      ∀ t, Crossing (P474.inputPath c w) a u t →
        ∀ D : ForkData z c a u w t,
          quantumClock 2 (redirectDisk z a u w) (redirectGeometry z c a u w)
            D.start = t

/-- Match the positive raw regions after separation, without comparing their
quantum boundary measures. Use D.trace/tours/label, P100.raw_iff and raw_index,
and the component transport argument of P470.Pre.region and Pre.dom in
P470LinkB. Adapt P470.Par.cut_back/cut_fwd to the supplied affine time change.
The negative cut is excluded by the open lower endpoint. -/
def Gap2 : Prop := S44.Q13_transport → S44.P5_3 →
  ∀ z ∈ F04.positiveQuadrant, ∀ c,
    ∀ a u, 0 < u → u < coordinate a z → ∀ᵐ w ∂signedInputLaw z c,
      ∀ t, Crossing (P474.inputPath c w) a u t →
        ∀ D : ForkData z c a u w t, ∀ s,
          ∃ ψ : ℕ → ℕ,
            BijOn ψ
              (positiveSpan (redirectDisk z a u w) (redirectGeometry z c a u w)
                D.start (D.start + s))
              (positiveSpan (childDisk c a u w t D.ch)
                (childGeometry c a u w t D.ch) 0 (D.rate * s)) ∧
            ∀ n ∈ positiveSpan (redirectDisk z a u w) (redirectGeometry z c a u w)
              D.start (D.start + s), RegionMatch D n (ψ n)

/-- Compare boundary masses for any matched positive pair of raw regions.
No existence or bijection of such pairs is assumed. Use rawCut/pulledDisk,
D.raw_eq/pinched, and chart composition as in P470Corr.field_comp and
P470Clock.link_mate. The parent disk has its genuine quantum measures a.e.;
do not assert covariance for junk disk records. -/
def Gap3 : Prop := S44.Q13_transport → S44.P5_3 →
  ∀ z ∈ F04.positiveQuadrant, ∀ c,
    ∀ a u, 0 < u → u < coordinate a z → ∀ᵐ w ∂signedInputLaw z c,
      ∀ t, Crossing (P474.inputPath c w) a u t →
        ∀ D : ForkData z c a u w t, ∀ n m,
          n ∈ posi (redirectDisk z a u w) (redirectGeometry z c a u w) →
          D.start < rawT (redirectDisk z a u w) (redirectGeometry z c a u w) n →
          m ∈ posi (childDisk c a u w t D.ch) (childGeometry c a u w t D.ch) →
          0 < rawT (childDisk c a u w t D.ch) (childGeometry c a u w t D.ch) m →
          RegionMatch D n m →
          size (redirectDisk z a u w) (redirectGeometry z c a u w) n =
            size (childDisk c a u w t D.ch) (childGeometry c a u w t D.ch) m

theorem counts_of_bijection {d e : MarkedD} {g h : Geometry} {s t v : ℝ≥0}
    {ψ : ℕ → ℕ} (hb : BijOn ψ (positiveSpan d g s t) (positiveSpan e h 0 v))
    (hl : ∀ n ∈ positiveSpan d g s t, size d g n = size e h (ψ n)) (ε : ℝ) :
    counts d g s t ε = counts e h 0 v ε := by
  apply congrArg (Nat.cast : ℕ → ℝ)
  apply BijOn.ncard_eq (f := ψ)
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    have hn' : n ∈ positiveSpan d g s t := ⟨hn.1, hn.2.1⟩
    exact ⟨(hb.mapsTo hn').1, (hb.mapsTo hn').2, (hl n hn') ▸ hn.2.2⟩
  · intro n hn m hm he
    exact hb.injOn ⟨hn.1, hn.2.1⟩ ⟨hm.1, hm.2.1⟩ he
  · intro m hm
    obtain ⟨n, hn, he⟩ := hb.surjOn ⟨hm.1, hm.2.1⟩
    refine ⟨n, ⟨hn.1, hn.2, ?_⟩, he⟩
    rw [hl n hn, he]
    exact hm.2.2

theorem Gap2_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) : P933.Gap2 := by
  intro htr h z hz c a u hu huz
  filter_upwards [redirect_control htr h hz c a u hu huz,
    h1 htr h z hz c a u hu huz, h2 htr h z hz c a u hu huz,
    h3 htr h z hz c a u hu huz] with w hcontrol hstart hmatch hsize
  intro t hc D
  apply forkClocks_of_counts D hcontrol (hstart t hc D)
  intro s ε
  obtain ⟨ψ, hψ, hreg⟩ := hmatch t hc D s
  exact counts_of_bijection hψ (fun n hn => hsize t hc D n (ψ n)
    hn.1 hn.2.1 (hψ.mapsTo hn).1 (hψ.mapsTo hn).2.1 (hreg n hn)) ε

end CriticalFK.P981
