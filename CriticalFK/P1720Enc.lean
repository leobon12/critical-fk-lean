import CriticalFK.P1720Gen

/-! P1720, part 4: the sigma-algebra of `S05.Geometry` is not countably generated. Almost every sample can be read back from its values at
countably many times (`enc`), a point of a standard Borel space. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1720
open S05
open S44 (levelLaw crit IsTour Steady)

abbrev EG := (ℕ → ℂ × ℂ × ℝ × ℝ × ℝ≥0) × (ℕ → Bool × (ℝ≥0 × ℝ≥0))

def dt : ℕ → ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0

/-- The values at countably many times. -/
def enc (g : Geometry) : EG := (fun k => (g.full (dt k), g.trunk (dt k), g.driver (dt k), g.force (dt k), g.clock (dt k)),
  fun n => (decide (P106.has n g), P106.ends n g))

theorem meas_enc : Measurable enc := by
  have h : Measurable fun g : Geometry => (g.full, g.trunk, g.driver, g.force, g.clock, g.complete, g.excursion, decide (Continuous g.full),
    decide (Continuous g.trunk), decide (Continuous g.driver), decide (Continuous g.force)) := comap_measurable _
  refine (measurable_pi_iff.2 fun k => ?_).prodMk (measurable_pi_iff.2 fun n => ?_)
  · exact ((measurable_pi_apply (dt k)).comp h.fst).prodMk (((measurable_pi_apply (dt k)).comp h.snd.fst).prodMk
      (((measurable_pi_apply (dt k)).comp h.snd.snd.fst).prodMk (((measurable_pi_apply (dt k)).comp h.snd.snd.snd.fst).prodMk
        ((measurable_pi_apply (dt k)).comp h.snd.snd.snd.snd.fst))))
  · refine Measurable.prodMk (measurable_to_bool ?_) (P106.ends_meas n)
    convert P106.has_meas n using 1
    ext g
    exact decide_eq_true_iff

/-- What is used of an exploration to read it back. -/
def Nc (g : Geometry) : Prop := Steady g ∧ Continuous g.clock ∧ ∀ u, g.complete u = sInf {t | u < g.clock t}

theorem enc_inj {g g' : Geometry} (h : Nc g) (h' : Nc g') (e : enc g = enc g') : g = g' := by
  have hd : DenseRange dt := TopologicalSpace.denseRange_denseSeq _
  have e1 := fun k => congrFun (congrArg Prod.fst e) k
  have e2 := fun n => congrFun (congrArg Prod.snd e) n
  have a1 : g.full = g'.full := hd.equalizer h.1.1 h'.1.1 (funext fun k => congrArg (fun q => q.1) (e1 k))
  have a2 : g.trunk = g'.trunk := hd.equalizer h.1.2.1 h'.1.2.1 (funext fun k => congrArg (fun q => q.2.1) (e1 k))
  have a3 : g.driver = g'.driver := hd.equalizer h.1.2.2.1 h'.1.2.2.1 (funext fun k => congrArg (fun q => q.2.2.1) (e1 k))
  have a4 : g.force = g'.force := hd.equalizer h.1.2.2.2 h'.1.2.2.2 (funext fun k => congrArg (fun q => q.2.2.2.1) (e1 k))
  have a5 : g.clock = g'.clock := hd.equalizer h.2.1 h'.2.1 (funext fun k => congrArg (fun q => q.2.2.2.2) (e1 k))
  have a6 : g.complete = g'.complete := funext fun u => by rw [h.2.2, h'.2.2, a5]
  have a7 : g.excursion = g'.excursion := funext fun n => by
    have b1 : P106.has n g ↔ P106.has n g' := decide_eq_decide.1 (congrArg Prod.fst (e2 n))
    have b2 : P106.ends n g = P106.ends n g' := congrArg Prod.snd (e2 n)
    refine Option.ext fun q => ?_
    obtain ⟨a, s⟩ := q
    rw [P106.exc_iff, P106.exc_iff, b1, b2]
  cases g; cases g'
  simp only at a1 a2 a3 a4 a5 a6 a7
  subst a1 a2 a3 a4 a5 a6 a7
  rfl

theorem nc_of_tour {h : HField} (H : IsTour h (crit h)) : Nc (crit h) := ⟨S44.steady_crit h, H.clock.1, H.complete⟩

theorem sample_nc (hC : S44.CritMap_exists) (κ : Measure MarkedD) [IsFiniteMeasure κ] (hκ : ∀ᵐ d ∂κ, P112.Marks d) :
    ∀ᵐ v ∂κ.prod (levelLaw 0), Nc (S44.signedSample 0 v).2 := by
  have := P475.level_prob 0
  obtain ⟨N, h0, mN, hN⟩ := (S44.crit_spec hC).2.2.exists_measurable_mem
  have mc : Measurable fun v : MarkedD × Fld dWin =>
      S44.chordField 0 (P463.mk (v.1.1.2, v.1.2)).1 (P463.mk (v.1.1.2, v.1.2)).2 v.2 :=
    P463.measurable_chordMk.comp (f := fun v : MarkedD × Fld dWin => ((0 : ℝ), v.1.1.2, v.1.2, v.2))
      (measurable_const.prodMk (measurable_fst.fst.snd.prodMk (measurable_fst.snd.prodMk measurable_snd)))
  have h1 : ∀ᵐ v ∂κ.prod (levelLaw 0), S44.chordField 0 (P463.mk (v.1.1.2, v.1.2)).1 (P463.mk (v.1.1.2, v.1.2)).2 v.2 ∈ N := by
    refine (Measure.ae_prod_iff_ae_ae (mc mN)).2 (hκ.mono fun d hd => ?_)
    have hg : S44.GoodMarks d.1.2 d.2 := hd
    have e : P463.mk (d.1.2, d.2) = (d.1.2, d.2) := ite_eq_left hg
    simp only [e]
    exact P475.ae_pull (P463.measurable_chord 0 hg) (P463.map_chord 0 hg) h0
  filter_upwards [h1, Measure.quasiMeasurePreserving_fst.ae hκ] with v hv hd
  have hg : S44.GoodMarks v.1.1.2 v.1.2 := hd
  have e : P463.mk (v.1.1.2, v.1.2) = (v.1.1.2, v.1.2) := ite_eq_left hg
  rw [e] at hv
  show Nc (S07.signedExploration 0 v.1.1.2 v.1.2 v.2).geometry
  rw [S07.geometry_eq 0 _ _ _ hg]
  exact nc_of_tour (hN _ hv)

end CriticalFK.P1720
