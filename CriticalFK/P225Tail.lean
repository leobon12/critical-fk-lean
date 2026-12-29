import CriticalFK.P225Exit
import CriticalFK.P225Abs
import CriticalFK.P225Tip
import CriticalFK.P225Data
import IGBlueprint.Lib.N59_1FinPar

/-!
# P225: the true path after the cut

`Tail`: what is used of the path after the cut `σ`: the chart `ψ` of the target component `R` of the past, the stage `Y` with the field `g`
and the word `u` in this chart. `Reg2`: a pair of regions `O ⊆ O'` on which the artificial chart is inside the window `V`, and whose
border is not read in the protected range. `Tail.chg`: the coordinate change on the larger region.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace CriticalFK.P225

open IGBlueprint IGBlueprint.Lib S11
open IGBlueprint.Lib.N42_1Fin (Reg)
open IGBlueprint.Lib.N59_1Fin (Param)
open IGBlueprint.Lib.N72_8Fin.Tsn (StS)
open IGBlueprint.Lib.N62_4 (openingWord)
open QuantumZipper (Hbar)

/-- The path after the cut in the chart of its target component. -/
structure Tail (E : Set StS) (V U : Window) (f : SphereMap) (T : ProtectionCode) (p : DirectedPortion) (σ : ℝ)
    (ψ : SphereMap) (R : Region) (Y : Stage) (u : Word) (g : HField) : Prop where
  side : TrueSide U f ψ (p.part 0 σ).trace R
  poleR : pole ∉ R
  reg : Reg u Y
  life : Y.life = ⊤
  ord : u.ordered
  mem : (u, (Y, g)) ∈ E
  par : ∃ ξ, Param p (fun s => ψ (Y.path.run s)) ξ σ 1
  root : ψ (pt 0) = p.run σ
  loc : LocConn R (p.run σ)
  head : openingWord T.word = openingWord u
  dm : ∀ W J, Chg T.chart ψ (onSphere T.domain) R W J → (∀ x ∈ J, T.chart (realPt x) ∈ onSphere V) → Chg.DM T.chart ψ W J T.word u

/-- Two regions for a chart. -/
structure Reg2 (φ : SphereMap) (V : Window) (Q : Set Sph) (O O' : Set ℂ) : Prop where
  opn : IsOpen O
  opn' : IsOpen O'
  zero : (0 : ℂ) ∈ O
  bdd : Bornology.IsBounded O
  sub : closure O ⊆ O'
  inV : ∀ z ∈ O', 0 ≤ z.im → φ (pt z) ∈ onSphere V
  rim : ∀ z ∈ frontier O, 0 ≤ z.im → φ (pt z) ∉ Q

variable {E : Set StS} {V U : Window} {f : SphereMap} {T : ProtectionCode} {p : DirectedPortion} {σ : ℝ} {ψ : SphereMap} {R : Region}
  {Y : Stage} {u : Word} {g : HField} {Q : Set Sph} {O O' : Set ℂ}

theorem pole_notMem_onSphere (U : Window) : pole ∉ onSphere U := by
  rintro ⟨z, -, hz⟩; exact OnePoint.coe_ne_infty z hz

theorem onSphere_open (U : Window) : IsOpen (onSphere U) := OnePoint.isOpenEmbedding_coe.isOpenMap _ U.isOpen

theorem real_not_half (t : ℝ) : realPt t ∉ half := by
  rintro ⟨w, hw, e⟩
  have h1 : (0 : ℝ) < w.im := hw
  rw [OnePoint.coe_injective e] at h1
  simp at h1

theorem part_self (p : Curve) (t : ℝ) : (p.part t t).trace = {p.run t} := by
  rw [trace_part p le_rfl, Icc_self, image_singleton]

theorem Reg2.zero' (H2 : Reg2 T.chart V Q O O') : (0 : ℂ) ∈ O' := H2.sub (subset_closure H2.zero)

/-- **The coordinate change.** -/
theorem chg_of (S : TrueSide U f ψ (p.part 0 σ).trace R) (poleR : pole ∉ R) (hf : T.Fits V U f p σ) (H2 : Reg2 T.chart V Q O O') :
    Chg T.chart ψ (onSphere T.domain) R (Wr O') (Jr O') := by
  obtain ⟨hσ0, hσ1, hsimple, hsrc, ⟨hA, hA0, hAp⟩, -, hw, hrV, hmatch, -, -, -, htar, hcomp, hinc⟩ := hf
  have hRsub : R ⊆ onSphere U \ (p.part 0 σ).trace := by
    obtain ⟨z, -, h⟩ := S.comp
    rw [h]; exact connectedComponentIn_subset _ _
  have hO0 := H2.zero'
  have hWV : ∀ z ∈ Wr O', T.chart (pt z) ∈ onSphere T.domain ∩ onSphere V := fun z hz =>
    ⟨hA.1.2.2.1.mapsTo ⟨z, (Wr_sub hz).1, rfl⟩, H2.inV z (Wr_sub hz).2 (show (0 : ℝ) < z.im from (Wr_sub hz).1).le⟩
  refine ⟨hA, S.ext, pole_notMem_onSphere _, poleR, Wr_open H2.opn', Wr_sub.trans inter_subset_left, ?_, Jr_nhd H2.opn', fun x hx h => ?_⟩
  · obtain ⟨K, hK, hKσ, hKe⟩ := hcomp
    have h1 : T.chart '' (pt '' Wr O') ⊆ R := by
      refine comp_absorb S.comp (((Wr_pre H2.opn' hO0).image _ OnePoint.continuous_coe.continuousOn).image _ (hA.2.mono ?_)) ?_ ?_
      · rintro _ ⟨z, hz, rfl⟩; exact subset_closure ⟨z, (Wr_sub hz).1, rfl⟩
      · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        exact (hmatch.symm.subset (hWV z hz)).1
      · -- near the tip
        obtain ⟨r, hr, h2⟩ := Wr_root H2.opn' hO0
        have h0 : T.chart (pt 0) ∈ K := by rw [hA0, hsrc]; exact hKσ
        have h3 : Tendsto (fun z => T.chart (pt z)) (𝓝[H] (0 : ℂ)) (𝓝 (T.chart (pt 0))) := by
          have hz : pt 0 ∈ closure half := N9_8.realPt_mem_closure_half 0
          refine ((hA.2 (pt 0) hz).tendsto).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
          · exact (OnePoint.continuous_coe.tendsto _).mono_left nhdsWithin_le_nhds
          · exact eventually_mem_nhdsWithin.mono fun z hz => subset_closure ⟨z, hz, rfl⟩
        have hne : NeBot (𝓝[H] (0 : ℂ)) := by
          have := mem_closure_iff_nhdsWithin_neBot.1 (real_closure_H 0); rwa [Complex.ofReal_zero] at this
        obtain ⟨z, hz, hz'⟩ := ((h3.eventually (hK.mem_nhds h0)).and
          (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr)))).exists
        have h4 : T.chart (pt z) ∈ targetComponent T.domain T.chart (p.part σ σ) := by
          refine tc_start hA ?_ (hWV z (h2 hz')).1
          rw [part_self, disjoint_singleton_left, ← hsrc, ← hA0]
          intro h
          exact real_not_half 0 (by simpa [realPt] using MoT.Items.Sup.half_of hA (N9_8.realPt_mem_closure_half 0) (by simpa [realPt] using h))
        exact ⟨_, ⟨_, ⟨z, h2 hz', rfl⟩, rfl⟩, S.tc_sub rfl (hKe.symm.subset ⟨h4, hz⟩).1⟩
    exact fun z hz => h1 ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  · have h1 : T.chart (realPt x) ∈ onSphere V := H2.inV x hx.1 (by simp)
    have h2 := (hmatch.subset ⟨hRsub h, h1⟩).1
    exact real_not_half x (MoT.Items.Sup.half_of hA (N9_8.realPt_mem_closure_half x) h2)

theorem Tail.chg (L : Tail E V U f T p σ ψ R Y u g) (hf : T.Fits V U f p σ) (H2 : Reg2 T.chart V Q O O') :
    Chg T.chart ψ (onSphere T.domain) R (Wr O') (Jr O') := chg_of L.side L.poleR hf H2

theorem Tail.dm' (L : Tail E V U f T p σ ψ R Y u g) (hf : T.Fits V U f p σ) (H2 : Reg2 T.chart V Q O O') :
    Chg.DM T.chart ψ (Wr O') (Jr O') T.word u :=
  L.dm _ _ (L.chg hf H2) fun x hx => H2.inV x hx.1 (by simp)

theorem Tail.mvS_zero (L : Tail E V U f T p σ ψ R Y u g) (hf : T.Fits V U f p σ) (H2 : Reg2 T.chart V Q O O') :
    mvS T.chart ψ (Wr O') ((0 : ℝ) : ℂ) = pt 0 := by
  have h1 : T.chart (pt 0) = p.run σ := hf.2.2.2.2.1.2.1.trans hf.2.2.2.1
  exact (L.chg hf H2).mv_zero (Jr_zero H2.opn' H2.zero') (by rw [L.root]; exact L.loc) (L.root.trans h1.symm)

end CriticalFK.P225
