import CriticalFK.P1171Gaps
import CriticalFK.P1139Bdry
import CriticalFK.P724Chart
import CriticalFK.P1132Geom

/-! P1171: the one-parent statement for a side of a wall which does not contain the pole. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1171
open S10 P801 P1080 P202

theorem parent_record (hF : S43.U6_1a) (hJ : JointLocality) {V : S10.Wall} (hV : V.Valid)
    {t : Side} (hp : pole ∉ V.loop.trace) (hs : pole ∉ V.side t) {Ω : Type}
    (𝒦 : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (c e : ℝ)
    (he : 2 * heightGap ≤ |e - c|) {h g : Ω → Fld (sideWindow V t)}
    {E : Ω → Window} (hl : P.map h = gffLaw (sideWindow V t) (fun _ => c))
    (hE : ∀ᵐ ω ∂P, CellShape V t (E ω)) 
    (hR : FullRecord 𝒦 P (sideWindow V t) h g E)
    (hm : ∀ᵐ ω ∂P, ∀ φ : Test (sideWindow V t), tsupport φ ⊆ points (E ω) →
      g ω φ = ∫ z, e * φ z) :
    InOneCell P (sideWindow V t) c h E := by
  have hU := P1139.side_boundedDisk hV hp hs
  have hle := Lib.N25_1.measurableSet_le_window (sideWindow V t)
  let E' : Ω → Window := fun ω => if E ω ≤ sideWindow V t then E ω else ⊥
  have hEE : ∀ᵐ ω ∂P, E' ω = E ω := hR.sub.mono fun ω hω => ite_eq_left hω
  have hR' : FullRecord 𝒦 P (sideWindow V t) h g E' :=
    { le := hR.le
      hm := hR.hm
      gm := hR.gm
      om := Measurable.ite (hR.om hle) hR.om measurable_const
      sub := by filter_upwards [hR.sub, hEE] with ω h1 h2; rw [h2]; exact h1
      cond := fun A hA φ => (hR.cond A hA φ).trans
        (integral_congr_ae (ae_restrict_of_ae (hEE.mono fun ω hω => by simp only [hω]))) }
  have hfin := parent_bounded hF hJ.1 𝒦 P hU c e he hl hR'
    (fun ω => by
      show (if E ω ≤ sideWindow V t then E ω else ⊥) ≤ _
      split_ifs with h
      · exact h
      · exact bot_le)
    (by
      filter_upwards [hE, hEE] with ω h1 h2 hne
      rw [h2] at hne ⊢
      rcases h1 with h1 | ⟨W, s, hW, hpW, hsub, h1⟩
      · rw [h1] at hne; exact (not_nonempty_empty hne).elim
      · have hb := P1139.side_boundedDisk hW hpW (fun h => hs (hsub h))
        rw [h1]
        exact ⟨P724.connected_of_disk hb, P1132.simply hb.1⟩)
    (by filter_upwards [hm, hEE] with ω h1 h2; rw [h2]; exact h1)
  filter_upwards [hfin, hEE] with ω h1 h2
  rw [h2] at h1
  exact h1

theorem parent_plain (hF : S43.U6_1a) (hJ : JointLocality) {V : S10.Wall} (hV : V.Valid)
    {t : Side} (hp : pole ∉ V.loop.trace) (hs : pole ∉ V.side t) {Ω : Type}
    [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (c e : ℝ)
    (he : 2 * heightGap ≤ |e - c|) {h : Ω → Fld (sideWindow V t)} {E : Ω → Window}
    (hl : P.map h = gffLaw (sideWindow V t) (fun _ => c))
    (hE : ∀ᵐ ω ∂P, CellShape V t (E ω)) (hR : HasRecord P (sideWindow V t) h E e) :
    InOneCell P (sideWindow V t) c h E :=
  match hR with
  | ⟨𝒦, _, hR, hm⟩ => parent_record hF hJ hV hp hs 𝒦 (mΩ := mΩ) P c e he hl hE hR hm

end CriticalFK.P1171
