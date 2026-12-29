import CriticalFK.P475Sim

/-! P475: **the transfer theorem** for similar laws of rooted disks. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P475
open S05
open S04 (diskState DiskAut autMap automorphismLaw)
open S07 (freshMarked)
open S44 (levelLaw)
open P88 (autI autM)
open P231 (mv)

/-- The law `μ` gives all invariant tests the integral of the critical disks with length law `ρ`. -/
structure Sim (ρ : Measure ℝ) (μ : Measure S05.D) : Prop where
  form : ∀ᵐ d ∂μ, d.1 = diskState 2 d.1.1
  int : ∀ F, Tst F → ∫⁻ d, F d ∂μ = ∫⁻ d, F d ∂ρ.bind (S05.K 2)

variable {ρ : Measure ℝ} [IsFiniteMeasure ρ] {μ : Measure S05.D} [IsFiniteMeasure μ]

omit [IsFiniteMeasure ρ] [IsFiniteMeasure μ] in
theorem sim_mix (hρ : ∀ᵐ l ∂ρ, 0 < l) : Sim ρ (ρ.bind (S05.K 2)) := ⟨(ae_OK_bind hρ).mono fun _ h => h.form, fun _ _ => rfl⟩

omit [IsFiniteMeasure ρ] [IsFiniteMeasure μ] in
theorem Sim.near (h : Sim ρ μ) : Near ρ μ := by
  refine ⟨h.form, fun F hF h0 => ?_⟩
  have h1 := h.int F hF
  rw [lintegral_congr_ae h0, lintegral_zero] at h1
  exact (lintegral_eq_zero_iff hF.meas).1 h1

theorem ae_slice {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {m : Measure X} {P : Measure Y} [SFinite P] {f : X × Y → ℝ≥0∞}
    (h : AEMeasurable f (m.prod P)) : ∀ᵐ x ∂m, AEMeasurable (fun y => f (x, y)) P := by
  obtain ⟨g, mg, e⟩ := h
  exact (Measure.ae_ae_of_ae_prod e).mono fun x hx => ⟨fun y => g (x, y), mg.comp measurable_prodMk_left, hx⟩

/-- The disks in a random chart. -/
def spin (μ : Measure S05.D) : Measure S05.D := (μ.prod automorphismLaw).map fun p => mk (act2 (rd p.1, p.2))

theorem measurable_spin : Measurable fun p : S05.D × DiskAut => mk (act2 (rd p.1, p.2)) :=
  measurable_mk.comp (measurable_act2.comp ((measurable_rd.comp measurable_fst).prodMk measurable_snd))

instance spin_fin : IsFiniteMeasure (spin μ) := by
  have : IsProbabilityMeasure automorphismLaw := P88.haar_class.1
  unfold spin; infer_instance

theorem spin_rel {d : S05.D} (h : OK d) (g : DiskAut) : Rel g d (mk (act2 (rd d, g))) ∧ OK (mk (act2 (rd d, g))) := by
  have r := act_rel (rd d) g h.root
  rw [mk_rd h.form] at r
  exact ⟨r, h.move rfl r.1 ((act_norm (rd d) g).2 h.root)⟩

theorem near_spin (hρ : ∀ᵐ l ∂ρ, 0 < l) (h : Near ρ μ) : Near ρ (spin μ) := by
  have : IsProbabilityMeasure automorphismLaw := P88.haar_class.1
  refine ⟨MoT.S34J1.ae_map' measurable_spin (ae_of_all _ fun p => rfl), fun F hF h0 => MoT.S34J1.ae_map' measurable_spin ?_⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (h.null F hF h0), Measure.quasiMeasurePreserving_fst.ae (h.ok hρ)] with p a b
  obtain ⟨r, o⟩ := spin_rel b p.2
  rw [← hF.rel _ _ _ r o.root]; exact a

omit [IsFiniteMeasure ρ] [IsFiniteMeasure μ] in
theorem Near.add {μ' : Measure S05.D} (h : Near ρ μ) (h' : Near ρ μ') : Near ρ (μ + μ') :=
  ⟨ae_add_measure_iff.2 ⟨h.form, h'.form⟩, fun F hF h0 => ae_add_measure_iff.2 ⟨h.null F hF h0, h'.null F hF h0⟩⟩

/-- **The transfer theorem.** `G`: a property which holds almost surely for all laws near the critical disks; `Φ` does not depend on the
chart where `G` holds in both charts. -/
theorem transfer (hρ : ∀ᵐ l ∂ρ, 0 < l) (hs : Sim ρ μ) (b : ℝ) {G : S05.D → ℝ → Fld dWin → Prop} {Φ : S05.D × (ℝ × Fld dWin) → ℝ≥0∞}
    (hG : ∀ (κ : Measure S05.D) [IsFiniteMeasure κ], Near ρ κ → ∀ᵐ w ∂κ.prod (un.prod (levelLaw b)), G w.1 w.2.1 w.2.2)
    (hm : ∀ (κ : Measure S05.D) [IsFiniteMeasure κ], Near ρ κ → AEMeasurable Φ (κ.prod (un.prod (levelLaw b))))
    (hi : ∀ d d' θ u J, Rel θ d d' → G d u J → G d' u (mv θ J) → Φ (d, u, J) = Φ (d', u, mv θ J)) (h1 : ∀ w, Φ w ≤ 1) :
    ∫⁻ w, Φ w ∂μ.prod (un.prod (levelLaw b)) = ∫⁻ w, Φ w ∂(ρ.bind (S05.K 2)).prod (un.prod (levelLaw b)) := by
  have i2 : IsProbabilityMeasure automorphismLaw := P88.haar_class.1
  have i4 := level_prob b
  set P := un.prod (levelLaw b) with hP
  set m := μ + ρ.bind (S05.K 2) with hm0
  have n0 : Near ρ m := hs.near.add (near_mix hρ)
  have n1 : Near ρ (spin m) := near_spin hρ n0
  -- the integral over fraction and field
  let Ψ : S05.D → ℝ≥0∞ := fun d => ∫⁻ v, Φ (d, v) ∂P
  have hΨ1 : ∀ d, Ψ d ≤ 1 := fun d => (lintegral_mono fun v => h1 _).trans (by rw [lintegral_one, measure_univ])
  have mΨ : ∀ (κ : Measure S05.D) [IsFiniteMeasure κ], Near ρ κ → AEMeasurable Ψ κ := fun κ _ h => (hm κ h).lintegral_prod_right'
  obtain ⟨Ψ0, m0, e0⟩ := mΨ _ n1
  let Ψ1 : S05.D → ℝ≥0∞ := fun d => min (Ψ0 d) 1
  have m1 : Measurable Ψ1 := m0.min measurable_const
  have e1 : ∀ᵐ d ∂spin m, Ψ1 d = Ψ d := e0.mono fun d hd => by show min _ _ = _; rw [← hd]; exact min_eq_left (hΨ1 d)
  -- the same in another chart
  have key : ∀ᵐ d ∂m, ∀ᵐ g ∂automorphismLaw, Ψ1 (mk (act2 (rd d, g))) = Ψ d := by
    have a1 : ∀ᵐ d ∂m, ∀ᵐ g ∂automorphismLaw, Ψ1 (mk (act2 (rd d, g))) = Ψ (mk (act2 (rd d, g))) :=
      Measure.ae_ae_of_ae_prod (ae_of_ae_map measurable_spin.aemeasurable e1)
    have a2 : ∀ᵐ d ∂m, ∀ᵐ g ∂automorphismLaw, ∀ᵐ v ∂P, G (mk (act2 (rd d, g))) v.1 v.2 :=
      Measure.ae_ae_of_ae_prod (ae_of_ae_map measurable_spin.aemeasurable (Measure.ae_ae_of_ae_prod (hG _ n1)))
    have a3 : ∀ᵐ d ∂m, ∀ᵐ v ∂P, G d v.1 v.2 := Measure.ae_ae_of_ae_prod (hG _ n0)
    have a4 : ∀ᵐ d ∂m, ∀ᵐ g ∂automorphismLaw, AEMeasurable (fun v => Φ (mk (act2 (rd d, g)), v)) P := by
      exact Measure.ae_ae_of_ae_prod (ae_of_ae_map measurable_spin.aemeasurable (ae_slice (hm _ n1)))
    filter_upwards [a1, a2, a3, a4, n0.ok hρ] with d b1 b2 b3 b4 b5
    filter_upwards [b1, b2, b4] with g c1 c2 c4
    rw [c1]
    have mg : Measurable (Prod.map (id : ℝ → ℝ) (mv g)) := measurable_id.prodMap (measurable_mv _)
    have e : P.map (Prod.map (id : ℝ → ℝ) (mv g)) = P := by
      have h := Measure.map_prod_map un (levelLaw b) measurable_id (measurable_mv g)
      rw [Measure.map_id, mv_law] at h
      exact h.symm
    have e2 : ∫⁻ v, Φ (mk (act2 (rd d, g)), v) ∂P = ∫⁻ v, Φ (mk (act2 (rd d, g)), Prod.map id (mv g) v) ∂P := by
      conv_lhs => rw [← e]
      exact lintegral_map' (by rw [e]; exact c4) mg.aemeasurable
    show ∫⁻ v, Φ (mk (act2 (rd d, g)), v) ∂P = ∫⁻ v, Φ (d, v) ∂P
    rw [e2]
    refine lintegral_congr_ae ?_
    filter_upwards [b3, ae_pull mg e c2] with v k1 k2
    exact (hi _ _ g v.1 v.2 (spin_rel b5 g).1 k1 k2).symm
  -- the invariant version
  let f : HField × ℂ → ℝ≥0∞ := supG automorphismLaw act2 fun x => Ψ1 (mk x)
  have mf : Measurable f := measurable_supG measurable_act2 (m1.comp measurable_mk)
  have hf1 : ∀ x, f x ≤ 1 := fun x => essSup_le_of_ae_le _ (ae_of_all _ fun g => min_le_right _ _)
  have T := tst_of mf (supG_act _) hf1 zero_le_one
  have hF : ∀ᵐ d ∂m, (if ‖d.2‖ = 1 then f (rd d) else 0) = Ψ d := by
    filter_upwards [key, n0.ok hρ] with d a b
    rw [ite_eq_left b.root]
    show essSup (fun g => Ψ1 (mk (act2 (rd d, g)))) automorphismLaw = _
    rw [essSup_congr_ae a]
    exact essSup_const _ (NeZero.ne _)
  obtain ⟨f1, f2⟩ := ae_add_measure_iff.1 hF
  have r1 : ∫⁻ w, Φ w ∂μ.prod P = ∫⁻ d, Ψ d ∂μ := lintegral_prod _ (hm _ hs.near)
  have r2 : ∫⁻ w, Φ w ∂(ρ.bind (S05.K 2)).prod P = ∫⁻ d, Ψ d ∂ρ.bind (S05.K 2) := lintegral_prod _ (hm _ (near_mix hρ))
  rw [r1, r2, ← lintegral_congr_ae f1, ← lintegral_congr_ae f2]
  exact hs.int _ T

end CriticalFK.P475
