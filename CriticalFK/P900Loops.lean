import CriticalFK.P03PositiveWinding
import CriticalFK.P03SeparatorEssential
import CriticalFK.S17DefsBudgets

/-! P900: a separating closed curve with a rectifiable model contains a
separating Jordan curve. No hypotheses. -/
noncomputable section
open Set Filter Topology unitInterval
open scoped ENNReal Classical
open LQGMetric.MetricGeometry QuantumZipper.CA.Topo
namespace CriticalFK.P900

/-- `Ψ` is a rectifiable curve in a metric space with the same coincidences as `γ`.
Then the shortest essential loop of the trace of `Ψ` is simple. -/
theorem loop_extract {O E : Type*} [TopologicalSpace O] [MetricSpace E]
    (e : C(O, ℂ)) (he : Function.Injective e) (γ : C(I, O)) (h01 : γ 0 = γ 1)
    (h0 : ∀ t, e (γ t) ≠ 0) (hno : ¬ HasLogOn id (range (e ∘ γ)))
    (Ψ : C(I, E)) (hΨ : ∀ s t, Ψ s = Ψ t ↔ γ s = γ t)
    (hfin : eVariationOn Ψ univ < ∞) :
    ∃ δ : C(I, O), δ 0 = δ 1 ∧ InjOn δ (Iio (1 : I)) ∧ range δ ⊆ range γ ∧
      ∃ h : ∀ t, (e.comp δ) t ≠ 0, loopDeg (e.comp δ) h ≠ 0 := by
  let X := range Ψ
  let P : I → X := fun t => ⟨Ψ t, mem_range_self t⟩
  have hPc : Continuous P := Ψ.continuous.subtype_mk _
  have hPs : Function.Surjective P := by
    rintro ⟨_, t, rfl⟩
    exact ⟨t, rfl⟩
  have hPq : IsQuotientMap P := hPc.isClosedMap.isQuotientMap hPc hPs
  have hPe : ∀ s t, P s = P t ↔ γ s = γ t := fun s t => by
    rw [← hΨ]
    exact Subtype.ext_iff
  let g : X → O := fun x => γ (hPs x).choose
  have hg : ∀ t, g (P t) = γ t := fun t => (hPe _ _).1 (hPs (P t)).choose_spec
  have hgc : Continuous g := hPq.continuous_iff.2 (by
    have : g ∘ P = γ := funext hg
    rw [this]
    exact γ.continuous)
  have hgi : Function.Injective g := by
    intro x y hxy
    obtain ⟨s, rfl⟩ := hPs x
    obtain ⟨t, rfl⟩ := hPs y
    rw [hg, hg] at hxy
    exact (hPe s t).2 hxy
  let G : C(X, O) := ⟨g, hgc⟩
  let f : C(X, ℂ) := e.comp G
  let c : Path (P 0) (P 0) := ⟨⟨P, hPc⟩, rfl, (hPe _ _).2 h01.symm⟩
  have hfc : ∀ t, f (c t) = e (γ t) := fun t => congrArg e (hg t)
  have hlen : pathLength c < ∞ := by
    rw [PositiveQMetric.pathLength_eq_variation_univ]
    exact hfin
  obtain ⟨q, hq, hqc⟩ := P03.essential_subloop_of_no_log f (he.comp hgi) c
    (fun t => by rw [hfc]; exact h0 t) (by
      have : f ∘ c = e ∘ γ := funext hfc
      rwa [this])
  have hz : ∀ x ∈ range c, f x ≠ 0 := by
    rintro _ ⟨t, rfl⟩
    rw [hfc]
    exact h0 t
  obtain ⟨x, d, hd, -, hdi⟩ := P03.exists_simple_essential_loop
    (isCompact_range c.continuous) f hz q hq (hqc.trans_lt hlen)
  refine ⟨G.comp d.toContinuousMap, congrArg G hd.2.1, ?_, ?_, hd.2.2⟩
  · intro s hs t ht hst
    exact hdi hs ht (hgi hst)
  · rintro _ ⟨t, rfl⟩
    obtain ⟨s, hs⟩ := hPs (d t)
    exact ⟨s, (hg s).symm.trans (congrArg g hs)⟩

/-- The trace of a surrounding curve, seen from the centre, carries no logarithm. -/
theorem no_log_of_surrounds {O : IGBlueprint.Window} {γ : C(I, O)} {z : ℂ} {r R : ℝ}
    (h : S17.Surrounds γ z r R) :
    ¬ HasLogOn id (range fun t => (γ t).1 - z) := by
  obtain ⟨-, hr, hR, hband, hcross⟩ := h
  rintro ⟨L, hL, he⟩
  set J := range fun t => (γ t).1 - z with hJd
  have hJ : IsCompact J := isCompact_range (by fun_prop)
  have h0 : (0 : ℂ) ∉ J := by
    rintro ⟨t, ht⟩
    have := (hband t).1
    rw [dist_eq_norm] at this
    simp only at ht
    rw [ht, norm_zero] at this
    linarith
  have hRn : ‖((R + 1 : ℝ) : ℂ)‖ = R + 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hfar : ∀ w ∈ J, ‖w‖ < ‖((R + 1 : ℝ) : ℂ)‖ := by
    rintro _ ⟨t, rfl⟩
    have := (hband t).2
    rw [dist_eq_norm] at this
    rw [hRn]
    exact this.trans (by linarith)
  have hcomp := IGBlueprint.Lib.N28_1Fin.unsep_of_log hJ hL he hfar
  have hpc : IsPathConnected (connectedComponentIn Jᶜ 0) :=
    (hJ.isClosed.isOpen_compl.connectedComponentIn.isConnected_iff_isPathConnected).mp
      (isConnected_connectedComponentIn_iff.mpr h0)
  obtain ⟨p, hp⟩ := hpc.joinedIn 0 (mem_connectedComponentIn h0) _ hcomp
  obtain ⟨s, t, hst⟩ := hcross ⟨fun s => p s + z, by fun_prop⟩
    (by simpa using hr) (by
      simp only [ContinuousMap.coe_mk, p.target, dist_eq_norm, add_sub_cancel_right]
      rw [hRn]
      linarith)
  refine connectedComponentIn_subset _ _ (hp s) ⟨t, ?_⟩
  simp only [ContinuousMap.coe_mk] at hst
  simp only [← hst, add_sub_cancel_right]

/-- A loop of nonzero degree in the band surrounds the hole. -/
theorem surrounds_of_degree {O : IGBlueprint.Window} {δ : C(I, O)} {z : ℂ} {r R : ℝ}
    (h01 : δ 0 = δ 1) (hr : 0 < r) (hR : r < R)
    (hband : ∀ t, r < dist (δ t).1 z ∧ dist (δ t).1 z < R)
    (q : C(I, ℂ)) (hq : ∀ t, q t = (δ t).1 - z)
    (hdeg : ∃ h : ∀ t, q t ≠ 0, loopDeg q h ≠ 0) :
    S17.Surrounds δ z r R := by
  refine ⟨h01, hr, hR, hband, fun p hp0 hp1 => ?_⟩
  by_contra hn
  push Not at hn
  obtain ⟨h, hd⟩ := hdeg
  obtain ⟨L, hL⟩ := exists_lift_exp q h
  have hq01 : q 0 = q 1 := by rw [hq, hq, h01]
  let J := range q
  have hI : (fun t : ℝ => q (projIcc 0 1 zero_le_one t)) '' Icc 0 1 = J := by
    ext w
    constructor
    · rintro ⟨t, -, rfl⟩
      exact mem_range_self _
    · rintro ⟨t, rfl⟩
      exact ⟨t, t.2, by simp⟩
  have hball : Metric.ball (0 : ℂ) r ⊆ Jᶜ := by
    rintro w hw ⟨t, rfl⟩
    have := (hband t).1
    rw [dist_eq_norm, ← hq] at this
    rw [mem_ball_zero_iff] at hw
    linarith
  have h1 : p 0 - z ∈ connectedComponentIn Jᶜ 0 :=
    (convex_ball (0 : ℂ) r).isPreconnected.subset_connectedComponentIn
      (Metric.mem_ball_self hr) hball (by
        rw [mem_ball_zero_iff, ← dist_eq_norm]; exact hp0)
  have hS : IsPreconnected (range fun s => p s - z) :=
    isPreconnected_range (by fun_prop)
  have hSJ : (range fun s => p s - z) ⊆ Jᶜ := by
    rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
    rw [hq] at ht
    exact hn s t (sub_left_injective ht).symm
  have h2 : p 1 - z ∈ connectedComponentIn Jᶜ 0 := by
    rw [connectedComponentIn_eq h1]
    exact hS.subset_connectedComponentIn (mem_range_self 0) hSJ (mem_range_self 1)
  have hlog := IGBlueprint.Lib.N28_1Fin.lift_eq_of_unsep
    (γ := fun t : ℝ => q (projIcc 0 1 zero_le_one t))
    (l := fun t : ℝ => L (projIcc 0 1 zero_le_one t)) (p := p 1 - z)
    zero_le_one (q.continuous.comp continuous_projIcc).continuousOn
    (L.continuous.comp continuous_projIcc).continuousOn (fun t _ => hL _)
    (by simpa using hq01) (fun t _ => by
      have := (hband (projIcc 0 1 zero_le_one t)).2
      rw [dist_eq_norm, ← hq] at this
      rw [dist_eq_norm] at hp1
      exact this.trans hp1) (by rw [hI]; exact h2)
  have he := loopDeg_eq_of_lift q h hq01 L.continuous hL
  have hl : L 0 = L 1 := by simpa using hlog
  rw [hl, sub_self] at he
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  exact hd (by exact_mod_cast (mul_eq_zero.1 he.symm).resolve_right h2pi)

/-- Extraction of a surrounding simple circuit from a surrounding curve which has a
rectifiable model. -/
theorem circuit_of_surrounds {O : IGBlueprint.Window} {E : Type*} [MetricSpace E]
    {γ : C(I, O)} {z : ℂ} {r R : ℝ} (h : S17.Surrounds γ z r R)
    (Ψ : C(I, E)) (hΨ : ∀ s t, Ψ s = Ψ t ↔ γ s = γ t)
    (hfin : eVariationOn Ψ univ < ∞) :
    ∃ δ : C(I, O), S17.SimpleCircuit δ ∧ S17.Surrounds δ z r R ∧ range δ ⊆ range γ := by
  let e : C(O, ℂ) := ⟨fun w => w.1 - z, by fun_prop⟩
  have he : Function.Injective e := fun a b hab => Subtype.ext (sub_left_injective hab)
  obtain ⟨δ, h01, hi, hsub, hdeg⟩ := loop_extract e he γ h.1 (fun t h0 => by
    have h1 := (h.2.2.2.1 t).1
    have h2 : (γ t).1 - z = 0 := h0
    rw [dist_eq_norm, h2, norm_zero] at h1
    linarith [h.2.1]) (no_log_of_surrounds h) Ψ hΨ hfin
  refine ⟨δ, ⟨h01, hi.mono fun t ht => ht.2⟩, ?_, hsub⟩
  refine surrounds_of_degree h01 h.2.1 h.2.2.1 (fun t => ?_) (e.comp δ) (fun t => rfl) hdeg
  obtain ⟨s, hs⟩ := hsub (mem_range_self t)
  rw [← hs]
  exact h.2.2.2.1 s

end CriticalFK.P900
