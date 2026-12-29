import CriticalFK.P208BoundaryLocal
import CriticalFK.P208LocalCoverage

noncomputable section
open MeasureTheory Set Filter Topology Metric
open IGBlueprint hiding Wall
namespace CriticalFK.P208
open S10

/-- The field limits turn equality of local directed records into equality
of physical side germs. This also covers walls with different global parents. -/
theorem common_arc_left_germ {J J' : AuxiliaryField} {U : Window}
    (hJ : localField U J = localField U J') {W V : Wall}
    (hW : W.Valid) (hV : V.Valid) (LW : P209.Limit J W) (LV : P209.Limit J' V)
    (hl : W.level = V.level) {a : Curve}
    (haW : S10.DirectedOn W a) (haV : S10.DirectedOn V a)
    {z : Sph} (hz : z ∈ a.openTrace) (hzU : z ∈ onSphere U) :
    ∃ N : Region, IsOpen N ∧ z ∈ N ∧ N ⊆ onSphere U ∧
      W.left ∩ N = V.left ∩ N := by
  obtain ⟨w, hwU, rfl⟩ := hzU
  obtain ⟨M, hM, hwM, heM⟩ := common_directed_trace_germ hW hV haW haV hz
  have hO : IsOpen (pt ⁻¹' M ∩ points U) :=
    (hM.preimage OnePoint.continuous_coe).inter U.isOpen
  obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.mp hO w ⟨hwM, hwU⟩
  have he : P39.planeTrace W.loop ∩ ball w ε = P39.planeTrace V.loop ∩ ball w ε := by
    ext x
    constructor
    · rintro ⟨hx, hxb⟩
      have h : pt x ∈ V.loop.trace ∩ M := heM ▸ ⟨hx, (hεO hxb).1⟩
      exact ⟨h.1, hxb⟩
    · rintro ⟨hx, hxb⟩
      have h : pt x ∈ W.loop.trace ∩ M := heM ▸ ⟨hx, (hεO hxb).1⟩
      exact ⟨h.1, hxb⟩
  have hw : w ∈ P39.planeTrace W.loop :=
    directedOn_trace hW haW ((image_mono Ioo_subset_Icc_self) hz)
  refine ⟨pt '' ball w (ε / 16),
    OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball,
    ⟨w, mem_ball_self (by positivity), rfl⟩, ?_,
    local_left_eq hJ hW hV LW LV hl hε hw (hεO.trans inter_subset_right) he⟩
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, (hεO (ball_subset_ball (by linarith : ε / 16 ≤ ε) hx)).2, rfl⟩

/-- Local determination in the countable conditional experiment. The
counting identities transfer arcs and full loops; boundary characters
then transfer the actual side germs, simultaneously for every occurrence. -/
theorem P6_1_local_of (hb : CriticalFK.S10.U6_1b) (hh : CriticalFK.S10.U6_1h)
    (hl : CriticalFK.S10.L6_2) : CriticalFK.S10.P6_1_local := by
  intro Ω _ P _ U J hJ
  have hvalid : ∀ᵐ ω ∂P, ∀ p : Bool, ∀ n : ℕ, ValidSystem p (walls p (J n ω)) := by
    apply ae_all_iff.mpr
    intro p
    apply ae_all_iff.mpr
    intro n
    have h := (hh p).1.2.2
    rw [← (hJ.1 n).2] at h
    exact ae_of_ae_map (hJ.1 n).1.aemeasurable h
  have hlimits : ∀ᵐ ω ∂P, ∀ p : Bool, ∀ n : ℕ, ∀ W,
      Occurs (walls p (J n ω)) W → P209.Limit (J n ω) W := by
    apply ae_all_iff.mpr
    intro p
    apply ae_all_iff.mpr
    intro n
    have h := P209.walls_limit hb hh p
    rw [← (hJ.1 n).2] at h
    exact ae_of_ae_map (hJ.1 n).1.aemeasurable h
  filter_upwards [hvalid, hlimits, countableExtensions_localField U hJ,
    resampled_local_match_of hb hh hl U hJ] with ω hv hL hf hm
  have hmatch : ∀ m n : ℕ, ∀ p : Bool,
      MatchesGerms (onSphere U) (walls p (J m ω)) (walls p (J n ω)) := by
    intro m n p W hW z hz
    obtain ⟨V, hV, hzV, he, hWV⟩ := hm m n p W hW z hz
    refine ⟨V, hV, hzV, he, ?_⟩
    rcases hWV with hs | ⟨b, a, haW, haV, hza, -⟩
    · exact ⟨onSphere U, OnePoint.isOpenEmbedding_coe.isOpenMap _ U.isOpen,
        hz.2, Subset.rfl, congrArg (fun L => L ∩ onSphere U) hs.2.1⟩
    · exact common_arc_left_germ (hf m n) (hv p m |>.1 W hW |>.1)
        (hv p n |>.1 V hV |>.1) (hL p m W hW) (hL p n V hV) he
        haW.2.2.1 haV.2.2.1 hza hz.2
  intro m n p
  exact sameLocalWalls_of_matchesGerms (hv p m) (hv p n) (hmatch m n p) (hmatch n m p)

end CriticalFK.P208
