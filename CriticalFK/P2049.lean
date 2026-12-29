import CriticalFK.P2049Ring
import CriticalFK.P2049Step
import CriticalFK.P2104
import CriticalFK.P1856Plan

/-! P2049: **`P1856.Gap5`**, rings do not collapse: far parts of one ring stay apart in the limit. Deterministic part: `rings_apart` (one good sample with one nice exploration which it shows). The exploration comes from the clause
`K13.HasExploration` of `IsSurface`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2049
open I01 S03 P1374
open P1867 (Seen)
open P2067 (Toured)

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω} {D : K13.Data} {V : S12.Address → K13.Visit}

theorem empty_apart {X : PalmSample} (f : ST1.FlagSphere (ST1.representative X.2.1.1.1).1.val → ST1.Sphere) (r : RingPanel (ST1.representative X.2.1.1.1)) (h : r.length = 0) (l ρ : ℝ) :
    P1856.PanelApart f r l ρ := fun i => absurd i.isLt (by omega)

/-- The rings with one rank. -/
theorem rank_apart (S : P1860.Fit x ω) (S' : Seen x.primary ω) (T : Toured (surfaceInput x ω) D V) {δ : ℝ} (hδ : 0 < δ) (a : S12.Address) {κ : ℚ} (hκ : 0 < κ) (r : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ j in atTop, ∀ l z e, (jumpIndices (x.primary.finite j ω) a (x.primary.scale j) κ true)[r]? = some l → requestState (x.primary.finite j ω) a l = some z →
      (requestTrace (x.primary.finite j ω) a)[l]? = some e → P1856.PanelApart (x.primary.placement ω j) (facePanel (x.primary.finite j ω).2.1 z e) (δ * x.primary.scale j) ρ := by
  by_cases h : ∃ᶠ j in atTop, ((jumpIndices (x.primary.finite j ω) a (x.primary.scale j) κ true)[r]?).isSome
  · obtain ⟨b, ρ, H, hE⟩ := rank_run S S' hκ h
    obtain ⟨ρ', hρ', h1⟩ := run_apart S T H hE hδ
    exact ⟨ρ', hρ', h1.mono fun j hj l z e e1 e2 e3 => ringAt_eq e1 e2 e3 ▸ hj⟩
  · exact ⟨1, one_pos, (not_frequently.1 h).mono fun j hj l z e e1 => absurd (by rw [e1]; rfl) hj⟩

/-- **One good sample.** -/
theorem rings_apart (S : P1860.Fit x ω) (S' : Seen x.primary ω) (T : Toured (surfaceInput x ω) D V) : P1856.RingsApart x.primary ω := by
  have g := S.sam.fine.base
  intro δ hδ
  constructor
  · obtain ⟨H, -⟩ := P2137.central_run S'
    refine run_apart S T H (fun ε hε => ?_) hδ
    filter_upwards [S'.typ.conv.caller [], (S'.slice ε hε).1] with j ⟨c, hc, _⟩ h
    unfold finiteCaller at hc
    obtain ⟨pair, h1, -⟩ := Option.bind_eq_some_iff.mp hc
    exact central_paced h1 h
  · intro a
    obtain ⟨κ, hκ, hκδ⟩ := exists_rat_btwn (show (0 : ℝ) < δ / 2 by positivity)
    have hκ : 0 < κ := by exact_mod_cast hκ
    obtain ⟨v, hv, -⟩ := S'.bits a
    obtain ⟨N, hN⟩ := jumps_bounded g hv hκ true
    choose ρ hρ hr using rank_apart S S' T hδ a hκ
    have hmin : ∀ᶠ σ : ℝ in 𝓝[>] 0, ∀ r ∈ Finset.range N, σ < ρ r :=
      (Finset.eventually_all _).2 fun r _ => mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (hρ r))
    obtain ⟨σ, h1, h0⟩ := (hmin.and self_mem_nhdsWithin).exists
    refine ⟨σ, h0, ?_⟩
    filter_upwards [hN, (Finset.eventually_all (Finset.range N)).2 fun r _ => hr r, (S'.slice (δ / 2) (by positivity)).2 a, g.scale.eventually_gt_atTop 0]
      with j j1 j2 j3 hP l z e hz he
    obtain ⟨hev, -⟩ := P872.request_step hz he
    cases hs : e.step with
    | bridge s k => exact empty_apart _ _ (by unfold facePanel; rw [hs]; rfl) _ _
    | face s runs =>
      intro i i' d1 d2 t t' ht ht' p p'
      have hb := face_base hev hs
      have hw := (face_paced hev hs (j3 e (List.mem_of_getElem? he) s runs hs)).whole hb
      rw [P1481.panel_outer hev hs] at hw
      have hlen : (κ : ℝ) * x.primary.scale j < runs.length := by
        have : (κ : ℝ) * x.primary.scale j < δ / 2 * x.primary.scale j := mul_lt_mul_of_pos_right hκδ hP
        nlinarith
      obtain ⟨r, hr', hrl⟩ := List.getElem_of_mem (face_jump he hs hlen)
      have hrN := Finset.mem_range.2 (hr'.trans_le j1)
      exact (h1 r hrN).le.trans (j2 r hrN l z e (by rw [List.getElem?_eq_getElem hr', hrl]) hz he i i' d1 d2 t t' ht ht' p p')

theorem gap5_of (H : P1860.CutInputs) (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P1856.Gap5 := by
  intro κ Ω _ x hx
  obtain ⟨q, hq⟩ := P589.surface_explored hx
  have := hq.markov
  filter_upwards [P1860.fit_ae h1 h3 hx, P2104.toured_ae H hx hq] with ω ⟨S, S'⟩ hT
  obtain ⟨D, V, T⟩ := hT.exists
  exact rings_apart S S' T

/-- **`P1856.Gap5`.** All hypotheses are named statements of Sections 4 to 7 (as in `P2104.Gap2_of`). -/
theorem Gap5_of (h53 : CriticalFK.S07.P5_3) (h53' : CriticalFK.S44.P5_3) (h57 : CriticalFK.S07.P5_7_repaired) (mixed : CriticalFK.S44.P5_3_mixed)
    (dense : CriticalFK.S44.Q13_dense) (clock : CriticalFK.S44.Q17_clock) (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P1856.Gap5 :=
  gap5_of ⟨h53, h53', h57, mixed, dense, clock⟩ h1 h3

end CriticalFK.P2049
#print axioms CriticalFK.P2049.Gap5_of
#check (CriticalFK.P2049.Gap5_of : CriticalFK.S07.P5_3 → CriticalFK.S44.P5_3 → CriticalFK.S07.P5_7_repaired → CriticalFK.S44.P5_3_mixed →
  CriticalFK.S44.Q13_dense → CriticalFK.S44.Q17_clock → CriticalFK.S48.TreeExists → CriticalFK.S48.FanTheorem → CriticalFK.P1856.Gap5)
