import CriticalFK.P226Local
import CriticalFK.P226Tested
import IGBlueprint.Lib.N59_1FinTrkLat
import IGBlueprint.Lib.N59_1FinTrkClk
import IGBlueprint.Lib.N28_2P2Fam

/-!
# P226: restarts of a ride

`exists_ride`: the clock of the image of the path of a stage. `restart_clock`: the clock of the later stage on the same curve.
`strand_of`: a restart of the stage gives a strand of `P226Local`. `strand_zero`: the strand of the start.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real NNReal ENNReal

namespace CriticalFK.P226

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N42_1Fin (Reg)
open IGBlueprint.Lib.N43_1Fin (Rst)
open IGBlueprint.Lib.N27_4Fin (zipMap zipArg)
open IGBlueprint.Lib.N62_8Fin (Sample later)
open QuantumZipper (Hbar)

variable {φ : SphereMap} {X : Stage} {p : Curve} {κ : ℝ → ℝ≥0} {v : Word} {T : ℝ≥0} {t : ℝ} {C : Set Sample} {g : HField}

/-- **The clock of a ride.** -/
theorem exists_ride (hX : Reg v X) (hl : X.life = ⊤) (hc : ContinuousOn φ (closure half)) (hi : InjOn φ (closure half))
    (hp : p = X.path.map φ) : p.Simple ∧ ∃ κ, Clk p φ X 0 1 κ := by
  have hl0 : 0 < X.life := hl ▸ ENNReal.zero_lt_top
  obtain ⟨-, f2, f3, f4, -⟩ := hX.path_facts hl0 hl
  have hps : p.Simple := hp ▸ N61_4Fin.map_simple f3 hc (hi.mono f3) f4
  have hid : X.path.map id = X.path.part 0 1 := by
    rw [N1_1.part_zero_one]
    have h := part_of_map (G := id) f4 le_rfl one_pos le_rfl f4 f3 continuousOn_id (injOn_id _) rfl (image_id _)
    rwa [N1_1.part_zero_one] at h
  obtain ⟨κ₀, k⟩ := exists_clk (G := id) f4 f2 le_rfl one_pos le_rfl hX hl0 continuousOn_id (injOn_id _) rfl hid
  obtain ⟨ϖ, hϖ⟩ := map_param hps le_rfl one_pos le_rfl (hc.mono f3) (hi.mono f3) f4 (hp.symm.trans (N1_1.part_zero_one p).symm)
  have hsurj : ∀ t : ℝ, ∃ s, t ∈ Icc (0 : ℝ) 1 → s ∈ Icc (0 : ℝ) 1 ∧ ϖ s = t := fun t => by
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · obtain ⟨s, h2, h3⟩ := hϖ.surj ht; exact ⟨s, fun _ => ⟨h2, h3⟩⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose ψ hψ using hsurj
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s < t → ψ s < ψ t := fun s hs t ht hst => by
    by_contra hn
    have := hϖ.mono.monotoneOn (hψ t ht).1 (hψ s hs).1 (not_lt.1 hn)
    rw [(hψ t ht).2, (hψ s hs).2] at this
    exact absurd hst (not_lt.2 this)
  have e0 : ψ 0 = 0 := hϖ.mono.injOn (hψ 0 h01).1 h01 ((hψ 0 h01).2.trans hϖ.zero.symm)
  have e1 : ψ 1 = 1 := hϖ.mono.injOn (hψ 1 h11).1 h11 ((hψ 1 h11).2.trans hϖ.one.symm)
  have hlt : ∀ T : ℝ≥0, (T : ℝ≥0∞) < X.life := fun T => hl ▸ ENNReal.coe_lt_top
  refine ⟨hps, fun t => κ₀ (ψ t), le_rfl, one_pos, le_rfl, fun s hs t ht hst ht1 => ?_, ?_, fun _ _ => hlt _, fun _ _ _ => (hlt _).le,
    fun t ht ht1 => ?_, fun T hT => ?_, ?_⟩
  · refine k.mono _ (hψ s hs).1 _ (hψ t ht).1 (hm s hs t ht hst) ?_
    have := hm t ht 1 h11 ht1
    rwa [e1] at this
  · show κ₀ (ψ 0) = 0
    rw [e0]; exact k.zero
  · have h1 : ψ t < 1 := by have := hm t ht 1 h11 ht1; rwa [e1] at this
    have h2 := hϖ.run _ (hψ t ht).1
    rw [(hψ t ht).2, k.run _ (hψ t ht).1 h1] at h2
    exact h2
  · obtain ⟨s, hs, h1⟩ := k.surj T hT
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.le⟩
    have h2 : ϖ s ∈ Ico (0 : ℝ) 1 := by
      constructor
      · rw [← hϖ.zero]; exact hϖ.mono.monotoneOn h01 hs' hs.1
      · rw [← hϖ.one]; exact hϖ.mono hs' h11 hs.2
    refine ⟨ϖ s, h2, ?_⟩
    show κ₀ (ψ (ϖ s)) = T
    rw [hϖ.mono.injOn (hψ _ ⟨h2.1, h2.2.le⟩).1 hs' (hψ _ ⟨h2.1, h2.2.le⟩).2]; exact h1
  · have := hϖ.run 1 h11
    rw [hϖ.one, path_one hX.gen] at this
    exact this

theorem zip_maps (hX : Reg v X) (h0 : 0 < T) (hT : (T : ℝ≥0∞) ≤ X.life) : MapsTo (X.zipChart T) (closure half) (closure half) := by
  have hg := hX.geo h0 hT
  intro z hz
  induction z using OnePoint.rec with
  | infty => exact hg.inf.symm ▸ hz
  | coe z =>
    have h1 : z ∈ Hbar := N1_1.mem_closure_half hz
    show X.zipChart T (pt z) ∈ _
    rw [← N27_4Fin.pt_zip hg h1]
    exact N27_4Fin.pt_bar ((N27_4Fin.zip_plate hX h0 hT).maps h1)

/-- **The clock of the later stage on the curve.** -/
theorem restart_clock (h : Clk p φ X 0 1 κ) (hps : p.Simple) (hX : Reg v X) (hl : X.life = ⊤) (hc : ContinuousOn φ (closure half))
    (hi : InjOn φ (closure half)) (R : Re 4 C v X g T) (ht : t ∈ Ico (0 : ℝ) 1) (hT : κ t = T) :
    ∃ ξ, Param p (fun s => φ (X.zipChart T ((later X v T).path.run s))) ξ t 1 ∧
      ∀ s ∈ Ico (0 : ℝ) 1, (later X v T).path.run s ≠ pole ∧ X.zipChart T ((later X v T).path.run s) = pt (X.η (κ (ξ s))) ∧
        zipMap X T (value ((later X v T).path.run s)) = X.η (κ (ξ s)) := by
  have hlt : ∀ T : ℝ≥0, (T : ℝ≥0∞) < X.life := fun T => hl ▸ ENNReal.coe_lt_top
  have hg := hX.geo R.rst.pos (hlt T).le
  have hm : MapsTo (X.zipChart T) (closure half) (closure half) := zip_maps hX R.rst.pos (hlt T).le
  have hcc : ContinuousOn (φ ∘ X.zipChart T) (closure half) := hc.comp hg.cont hm
  have hbl : (later X v T).life = ⊤ := by rw [R.rst.life, hl, ENNReal.top_sub_coe]
  have hbl0 : 0 < (later X v T).life := hbl ▸ ENNReal.zero_lt_top
  obtain ⟨-, f2, f3, f4, -⟩ := R.reg.path_facts hbl0 hbl
  obtain ⟨h1, h2⟩ := h.tail hps hX R.rst R.reg ht hT hcc hg.inf (hi.mono (N4_1.trace_path_subset hX.gen))
  obtain ⟨ξ, hξ⟩ := map_param hps ht.1 ht.2 le_rfl (hcc.mono f3) h1 f4 h2
  refine ⟨ξ, hξ, fun s hs => ?_⟩
  have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.le⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hne : (later X v T).path.run s ≠ pole := fun e => hs.2.ne (f4 hs' h11 (e.trans f2.symm))
  have h3 : ξ s < 1 := by have := hξ.mono hs' h11 hs.2; rwa [hξ.one] at this
  have h4 : t ≤ ξ s := by have := hξ.mono.monotoneOn ⟨le_rfl, zero_le_one⟩ hs' hs.1; rwa [hξ.zero] at this
  have h5 := hξ.run s hs'
  rw [h.run _ ⟨ht.1.trans h4, h3.le⟩ h3] at h5
  have h6 : X.zipChart T ((later X v T).path.run s) = pt (X.η (κ (ξ s))) :=
    (hi (N4_1.trace_path_subset hX.gen (N42_1Fin.mem_path hX.gen _)) (hm (f3 (mem_image_of_mem _ hs'))) h5).symm
  refine ⟨hne, h6, ?_⟩
  unfold zipMap
  rw [N17_2Chart.pt_value hne, h6]; rfl

/-- Hidden marks are in the past, when all marks of the word are at the root. -/
theorem marks_past (hX : Reg v X) (h0 : 0 < T) (hT : (T : ℝ≥0∞) ≤ X.life) (hv : v.ordered) (hv0 : ∀ m ∈ v.marks, m = 0) {x : ℝ}
    (hx : x ∈ (X.reword v T).marks) (hx0 : x ≠ 0) : zipMap X T x ∈ X.η '' Icc 0 T := by
  obtain ⟨s, hs⟩ : ∃ s : Side, x ∈ s.ray := by
    rcases side_cases .right hx0 with h1 | ⟨s, h1, -⟩
    exacts [⟨_, h1⟩, ⟨_, h1⟩]
  obtain ⟨W, -, hd, h1, -, -, h2, h3⟩ := hX.alive h0 hT
  rw [(zip_chart hX h0 hT).mem_iff (real_mem x)]
  rcases h1 s x hs with h4 | ⟨y, hy, -, h5, h6⟩
  · exact h4
  exfalso
  obtain ⟨m, hm, h7⟩ := N42_1Fin.mark_side (h3 hv) hs hx
  rw [h2, N7_3Fin.atSide_pushed] at hm
  obtain ⟨m', hm', rfl⟩ := List.mem_map.1 hm
  have h8 : m'.1 = y := N42_1Fin.eq_of_loc hd hy h5 (h7.trans h6.symm)
  have h9 : m'.1 ∈ v.marks := by
    rw [N7_1H.mem_marks]
    cases s
    · exact Or.inr (Or.inl ⟨m', hm', rfl⟩)
    · exact Or.inr (Or.inr ⟨m', hm', rfl⟩)
  have h10 : (0 : ℝ) < s.sign * y := hy
  rw [← h8, hv0 _ h9, mul_zero] at h10
  exact lt_irrefl _ h10

/-- **The strand of a restart.** -/
theorem strand_of (hX : Reg v X) (hl : X.life = ⊤) (hv : v.ordered) (hv0 : ∀ m ∈ v.marks, m = 0) (R : Re 4 C v X g T) :
    Strand C g (X.η '' Icc 0 T) (X.η T) (zipMap X T) (zipArg X T) (X.reword v T) (later X v T).path (X.zipChart T) := by
  have hT : (T : ℝ≥0∞) ≤ X.life := hl ▸ le_top
  have hg := hX.geo R.rst.pos hT
  have hbl : (later X v T).life = ⊤ := by rw [R.rst.life, hl, ENNReal.top_sub_coe]
  obtain ⟨f1, -, f3, -, -⟩ := R.reg.path_facts (hbl ▸ ENNReal.zero_lt_top) hbl
  have hf : X.active 4 g T = coordField hWin (zipMap X T) (zipArg X T) (chi 4) g := by
    have h := N27_4Fin.active_pocket hX hT N28_2P2.plate_id 4 g
    have h1 : coordField hWin (fun z => z) (fun _ => 0) (chi 4) g = g := by
      have h2 := N21_2.pullAdd_id_restrict (U := hWin) (V := hWin) le_rfl g
      have h3 : restrictField hWin g = g := by
        rw [N25_2.restrictField_eq le_rfl, N79_2.restrictDist_self]
      unfold coordField
      simp only [mul_zero]
      exact h2.trans h3
    rw [h1] at h
    rw [h]
    congr 1
    funext z; exact zero_add _
  refine ⟨zip_zero hX R.rst.pos hT ▸ (zip_chart hX R.rst.pos hT).slit, ?_, f1, f3, fun z hz => ?_, hg.cont,
    fun x hx hx0 => marks_past hX R.rst.pos hT hv hv0 hx hx0⟩
  · rw [← hf]; exact R.mem
  · exact (N27_4Fin.pt_zip hg hz).symm

/-- **The strand of the start.** -/
theorem strand_zero (hX : Reg v X) (hl : X.life = ⊤) (hv0 : ∀ m ∈ v.marks, m = 0) (h : (v, (X.path, g)) ∈ C) :
    Strand C g {0} 0 (fun z => z) (fun _ => 0) v X.path id := by
  obtain ⟨f1, -, f3, -, -⟩ := hX.path_facts (hl ▸ ENNReal.zero_lt_top) hl
  have h1 : coordField hWin (fun z => z) (fun _ => 0) (chi 4) g = g := by
    have h2 := N21_2.pullAdd_id_restrict (U := hWin) (V := hWin) le_rfl g
    have h3 : restrictField hWin g = g := by
      rw [N25_2.restrictField_eq le_rfl, N79_2.restrictDist_self]
    unfold coordField
    simp only [mul_zero]
    exact h2.trans h3
  refine ⟨⟨N28_2P2.plate_id, isClosed_singleton, fun z hz e => ?_, rfl, rfl, fun s x hx => Or.inr ⟨Complex.ofReal_im x, ?_⟩,
    fun _ _ _ => tendsto_const_nhds⟩, by rw [h1]; exact h, f1, f3, fun _ _ => rfl, continuousOn_id, fun x hx hx0 => absurd (hv0 x hx) hx0⟩
  · have h2 : (0 : ℝ) < z.im := hz
    rw [mem_singleton_iff.1 e] at h2; exact lt_irrefl _ h2
  · show 0 < s.sign * (((x : ℝ) : ℂ).re - 0)
    rw [Complex.ofReal_re, sub_zero]; exact hx

end CriticalFK.P226
