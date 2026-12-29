import CriticalFK.P227Uniform
import CriticalFK.P227NearReadout
import IGBlueprint.Lib.N59_1FinPar
import IGBlueprint.Lib.N62_6FinGlu
import IGBlueprint.Lib.N14_1FinTrcPokFac

/-! Two callers which have the same region and the same fan trace in V. A passage of a
path of the one, inside V, is a foreign passage for the fan of the other (pp. 101–102). -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped Classical
namespace CriticalFK.P227
open P222

/-- The open fan trace in the disk. -/
def openFan (p : ℕ → Curve) : Set Sph := {z | ∃ g ∈ S10.fanExcursions dWin p, z ∈ g.openTrace}

/-- The same region and the same trace in V. -/
structure Agree (F₀ F : SphereMap) (p₀ p : ℕ → Curve) (V : Set Sph) : Prop where
  region : F₀ '' disc ∩ V = F '' disc ∩ V
  trace : F₀ '' openFan p₀ ∩ V = F '' openFan p ∩ V

/-- A curve on a crosscut with its ends on the boundary is the whole crosscut. -/
theorem crosscut_full {D : Set Sph} {g c : Curve} (hg : Crosscut D g)
    (hc : c.Simple) (hcg : c.trace ⊆ g.trace) (h0 : c.start ∉ D) (h1 : c.finish ∉ D) :
    c.trace = g.trace := by
  obtain ⟨x, hx, y, hy, hne, rfl, ex, ey⟩ := sub_arc hc hg.1 hcg
  have ends : ∀ w ∈ unitInterval, g.run w ∉ D → w = 0 ∨ w = 1 := by
    intro w hw hf
    by_contra hh
    push Not at hh
    exact hf (hg.2.1 (mem_image_of_mem _
      ⟨lt_of_le_of_ne hw.1 hh.1.symm, lt_of_le_of_ne hw.2 hh.2⟩))
  rw [trace_part_or hg.1 hx hy hne]
  rcases ends x hx (ex ▸ h0) with rfl | rfl <;> rcases ends y hy (ey ▸ h1) with rfl | rfl
  · exact absurd rfl hne
  · rw [min_eq_left zero_le_one, max_eq_right zero_le_one]; rfl
  · rw [min_eq_right zero_le_one, max_eq_left zero_le_one]; rfl
  · exact absurd rfl hne

section pair
variable {F₀ F : SphereMap} {p₀ p : ℕ → Curve} {V : Set Sph}

/-- The change of chart, on the part over V. -/
def change (F₀ F : SphereMap) : SphereMap := fun z => Function.invFunOn F (closure disc) (F₀ z)

theorem Agree.symm (ag : Agree F₀ F p₀ p V) : Agree F F₀ p p₀ V := ⟨ag.region.symm, ag.trace.symm⟩

theorem over_closure (hF : CallerMap F) (hF₀ : CallerMap F₀) (ag : Agree F₀ F p₀ p V)
    (hV : IsOpen V) {z : Sph} (hz : z ∈ closure disc) (hzV : F₀ z ∈ V) : F₀ z ∈ F '' closure disc := by
  have h1 : F₀ z ∈ closure (F₀ '' disc) := by
    have := hF₀.cont.image_closure (s := disc)
    exact this (mem_image_of_mem _ hz)
  have h2 : F₀ z ∈ closure (F '' disc) :=
    closure_mono (ag.region.subset.trans inter_subset_left) (hV.closure_inter ⟨h1, hzV⟩)
  exact closure_minimal (image_mono subset_closure)
    (compact_cdisc.image_of_continuousOn hF.cont).isClosed h2

theorem change_spec (hF : CallerMap F) (hF₀ : CallerMap F₀) (ag : Agree F₀ F p₀ p V)
    (hV : IsOpen V) {z : Sph} (hz : z ∈ closure disc) (hzV : F₀ z ∈ V) :
    change F₀ F z ∈ closure disc ∧ F (change F₀ F z) = F₀ z := by
  have h := over_closure hF hF₀ ag hV hz hzV
  exact ⟨Function.invFunOn_mem h, Function.invFunOn_eq h⟩

theorem same_interior (hF : CallerMap F) (hF₀ : CallerMap F₀) (ag : Agree F₀ F p₀ p V)
    {z w : Sph} (hz : z ∈ closure disc) (hw : w ∈ closure disc) (h : F₀ z = F w) (hzV : F₀ z ∈ V) :
    z ∈ disc ↔ w ∈ disc := by
  constructor
  · intro hd
    obtain ⟨w', hw', e⟩ := (ag.region.subset ⟨mem_image_of_mem _ hd, hzV⟩).1
    rwa [hF.inj hw (subset_closure hw') (h.symm.trans e.symm)]
  · intro hd
    obtain ⟨z', hz', e⟩ := (ag.region.superset ⟨mem_image_of_mem F hd, h ▸ hzV⟩).1
    rwa [hF₀.inj hz (subset_closure hz') (h.trans e.symm)]

theorem same_fan (hF₀ : CallerMap F₀) (ag : Agree F₀ F p₀ p V)
    (hp : openFan p₀ ⊆ disc) {z w : Sph} (hz : z ∈ closure disc)
    (h : F₀ z = F w) (hzV : F₀ z ∈ V) (hwf : w ∈ openFan p) : z ∈ openFan p₀ := by
  obtain ⟨z', hz', e⟩ := (ag.trace.superset ⟨mem_image_of_mem F hwf, h ▸ hzV⟩).1
  rwa [hF₀.inj hz (subset_closure (hp hz')) (h.trans e.symm)]

theorem change_cont (hF : CallerMap F) (hF₀ : CallerMap F₀) (ag : Agree F₀ F p₀ p V)
    (hV : IsOpen V) {S : Set Sph} (hS : S ⊆ closure disc) (hSV : F₀ '' S ⊆ V) :
    ContinuousOn (change F₀ F) S :=
  (N14_1FinTrcPok.cont_invFunOn compact_cdisc hF.cont hF.inj).comp (hF₀.cont.mono hS) fun z hz =>
    over_closure hF hF₀ ag hV (hS hz) (hSV (mem_image_of_mem _ hz))

theorem change_inj (hF : CallerMap F) (hF₀ : CallerMap F₀) (ag : Agree F₀ F p₀ p V)
    (hV : IsOpen V) {S : Set Sph} (hS : S ⊆ closure disc) (hSV : F₀ '' S ⊆ V) :
    InjOn (change F₀ F) S := fun z hz w hw e => by
  have h1 := (change_spec hF hF₀ ag hV (hS hz) (hSV (mem_image_of_mem _ hz))).2
  have h2 := (change_spec hF hF₀ ag hV (hS hw) (hSV (mem_image_of_mem _ hw))).2
  exact hF₀.inj (hS hz) (hS hw) (h1.symm.trans ((congrArg F e).trans h2))

theorem fan_in {x : Sph} (h : S11.GeometricFan dWin x p) : openFan p ⊆ disc := by
  rintro z ⟨g, hg, hz⟩
  have := (h.2.2.1.1 g hg).2.1 hz
  rwa [dWin_sphere] at this

theorem exc_closure {x : Sph} (h : S11.GeometricFan dWin x p) {g : Curve}
    (hg : g ∈ S10.fanExcursions dWin p) : g.trace ⊆ closure disc := by
  obtain ⟨j, u, v, hu, huv, hv, e, -⟩ := hg
  have := (h.2.2.2.2.1 j).2.2.2
  rw [dWin_sphere] at this
  rw [e, N15_1.trace_part _ hu huv.le hv]
  exact (image_mono (Icc_subset_Icc hu hv)).trans this

/-- A crosscut inside V is a crosscut of both fans. -/
theorem common_crosscut {x₀ x : Sph} (hF : CallerMap F) (hF₀ : CallerMap F₀)
    (ag : Agree F₀ F p₀ p V) (hV : IsOpen V) (h₀ : S11.GeometricFan dWin x₀ p₀)
    (h : S11.GeometricFan dWin x p) {g : Curve} (hg : g ∈ S10.fanExcursions dWin p₀)
    (hgV : F₀ '' g.trace ⊆ V) :
    ∃ g' ∈ S10.fanExcursions dWin p, change F₀ F '' g.trace = g'.trace := by
  have hgc := exc_closure h₀ hg
  have hcg := h₀.2.2.1.1 g hg
  have hsp : ∀ z ∈ g.trace, _ := fun z hz =>
    change_spec hF hF₀ ag hV (hgc hz) (hgV (mem_image_of_mem _ hz))
  have hcont := change_cont hF hF₀ ag hV hgc hgV
  have hinj := change_inj hF hF₀ ag hV hgc hgV
  have hop : g.openTrace ⊆ g.trace := image_mono Ioo_subset_Icc_self
  have hS : ∀ z ∈ change F₀ F '' g.openTrace, z ∈ onSphere dWin ∧
      ∃ g ∈ S10.fanExcursions dWin p, z ∈ g.openTrace := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨s1, s2⟩ := hsp z (hop hz)
    have h1 : change F₀ F z ∈ openFan p :=
      same_fan hF ag.symm (fan_in h) s1 s2
        (s2 ▸ hgV (mem_image_of_mem _ (hop hz))) ⟨g, hg, hz⟩
    exact ⟨by rw [dWin_sphere]; exact fan_in h h1, h1⟩
  have hSc : IsPreconnected (change F₀ F '' g.openTrace) :=
    (isPreconnected_Ioo.image _ (continuous_run g).continuousOn).image _ (hcont.mono hop)
  have hm : g.run (1 / 2) ∈ g.openTrace := mem_image_of_mem _ ⟨by norm_num, by norm_num⟩
  obtain ⟨-, g', hg', hmg'⟩ := hS _ (mem_image_of_mem _ hm)
  have h1 := piece_in h hSc hS hg' (mem_image_of_mem _ hm) hmg'
  have hcl : change F₀ F '' g.trace ⊆ g'.trace := by
    have e : g.trace ⊆ closure g.openTrace := by
      have := image_closure_subset_closure_image (s := Ioo (0:ℝ) 1) (continuous_run g)
      rwa [closure_Ioo zero_ne_one] at this
    have h2 : g.trace = closure g.openTrace := Subset.antisymm e
      (closure_minimal hop (isCompact_Icc.image (continuous_run g)).isClosed)
    have h3 := ContinuousOn.image_closure (s := g.openTrace) (f := change F₀ F) (h2 ▸ hcont)
    rw [← h2] at h3
    exact h3.trans (closure_minimal (h1.trans (image_mono Ioo_subset_Icc_self))
      (isCompact_Icc.image (continuous_run g')).isClosed)
  have hK : IsCompact g.trace := isCompact_Icc.image (continuous_run g)
  have htr : (g.map (change F₀ F)).trace = change F₀ F '' g.trace :=
    N4_1.trace_map_compact hK subset_rfl hcont
  have hsim : (g.map (change F₀ F)).Simple := N9_3Fin.simple_map' hK hcg.1 subset_rfl hcont hinj
  have hO : IsOpen (disc : Set Sph) := disc_open
  have m0 : g.start ∈ g.trace := mem_image_of_mem _ ⟨le_rfl, zero_le_one⟩
  have m1 : g.finish ∈ g.trace := mem_image_of_mem _ ⟨zero_le_one, le_rfl⟩
  have off : ∀ z ∈ g.trace, z ∈ frontier (onSphere dWin) → change F₀ F z ∉ disc := by
    intro z hz hf hd
    rw [dWin_sphere, hO.frontier_eq] at hf
    obtain ⟨s1, s2⟩ := hsp z hz
    exact hf.2 ((same_interior hF hF₀ ag (hgc hz) s1 s2.symm (hgV (mem_image_of_mem _ hz))).2 hd)
  have hcg' := h.2.2.1.1 g' hg'
  rw [dWin_sphere] at hcg'
  refine ⟨g', hg', htr ▸ crosscut_full hcg' hsim (htr.trans_subset hcl) ?_ ?_⟩
  · rw [N62_6Fin.start_map' hcont]; exact off _ m0 hcg.2.2.1
  · rw [N62_6Fin.finish_map' hcont]; exact off _ m1 hcg.2.2.2

end pair

end CriticalFK.P227
#print axioms CriticalFK.P227.common_crosscut
