import CriticalFK.P2122Sweep

/-! P2122: losses and gains of a designated bridge converge; one jump in general. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical NNReal
namespace CriticalFK.P2122
open I01 S08 P564 P965 P656 P1192 F14

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

/-- Loss and gain of one step. -/
theorem one_step {n : S12.Address} {l : ℕ} {e} (hd : ∃ d, mosaicCaller x n = some d) (he : (mosaicTrace x n)[l]? = some e) (σ : Side) :
    ((loss x n l (l+1) σ : ℕ) : ℤ) = (if e.step.side = σ then max (-e.step.increment) 0 else 0) ∧
    ((gain x n l (l+1) σ : ℕ) : ℤ) = (if e.step.side = σ then max e.step.increment 0 else 0) := by
  obtain ⟨d,hd⟩ := hd
  obtain ⟨z,hz,-⟩ := P872.step_data hd he
  have h1 := len_step hz he σ
  have h2 : low x n l (l+1) σ = min (low x n l l σ) (sideLen x n (l+1) σ) := P965.low_succ le_rfl σ
  rw [P965.low_self] at h2
  unfold loss gain
  rw [h2]
  split_ifs at h1 ⊢ with h
  · rcases le_total (sideLen x n l σ) (sideLen x n (l+1) σ) with h3 | h3
    · rw [min_eq_left h3]; omega
    · rw [min_eq_right h3]; omega
  · rw [show sideLen x n (l+1) σ = sideLen x n l σ by omega]; simp

/-- The step of a designated jump. -/
theorem jump_event (h : c.Realized x P m) {t r} (hr : requestAt c t = some r) (hj : r.isJump = true) :
    ∃ p e, (finiteMosaicPieces x P c.key.requests m)[t]? = some p ∧ p.request = r ∧ p.events = [e] ∧
      (∃ d, mosaicCaller x r.address = some d) ∧ (mosaicTrace x r.address)[p.first]? = some e ∧
      (∀ σ, ((lossAt c t σ x P m : ℕ) : ℤ) = if e.step.side = σ then max (-e.step.increment) 0 else 0) ∧
      ∀ σ, ((gainAt c t σ x P m : ℕ) : ℤ) = if e.step.side = σ then max e.step.increment 0 else 0 := by
  have hg := P1192.pieces_get c x P m t
  rw [hr] at hg
  obtain ⟨p,hp,hq⟩ := Option.map_eq_some_iff.1 hg
  have hv := h.1.2.1 p (List.mem_of_getElem? hp)
  have hread := P1118.piece_get hp
  rw [hq] at hread
  obtain ⟨z,hz⟩ := Option.isSome_iff_exists.1 hv.2.1
  have hd : ∃ d, mosaicCaller x r.address = some d := by
    cases hc : mosaicCaller x r.address with
    | some d => exact ⟨d,rfl⟩
    | none =>
      exfalso
      rw [hread] at hz
      cases r <;> simp only [MosaicRequest.isJump, Bool.false_eq_true] at hj <;>
        simp only [readMosaicPiece, mosaicJump, mosaicJumpIndices, mosaicTrace, MosaicRequest.address, mosaicState] at hz hc <;>
        simp [hc] at hz
  have hv' := hv
  rw [hread] at hv'
  obtain ⟨d,hd'⟩ := hd
  obtain ⟨e,y,h1,h2,h3,-⟩ := P872.jump_read hd' hj rfl hv'
  rw [← hread] at h1 h2 h3
  have hev : p.events = [e] := by
    cases r <;> simp only [MosaicRequest.isJump, Bool.false_eq_true] at hj
    all_goals
      rw [hread] at h1 hz ⊢
      simp only [readMosaicPiece, MosaicRequest.address] at h1 hz ⊢
      split at hz
      · simp at hz
      · rename_i j e' hj
        obtain ⟨j',h4,h5⟩ := Option.bind_eq_some_iff.1 hj
        obtain ⟨e'',h6,h7⟩ := Option.bind_eq_some_iff.1 h5
        cases Option.some.inj h7
        simp only [hj] at h1 ⊢
        cases h6.symm.trans h1
        rfl
  refine ⟨p,e,hp,hq,hev,⟨d,hd'⟩,h1,fun σ => ?_,fun σ => ?_⟩
  · rw [← (one_step ⟨d,hd'⟩ h1 σ).1]; simp [lossAt, hp, hq, h3]
  · rw [← (one_step ⟨d,hd'⟩ h1 σ).2]; simp [gainAt, hp, hq, h3]

section
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {F : LocalReaders} {L : BlockLimits Ω}
  {c : FiniteChartCode} {bound : ℕ} {s : ChartScales}

theorem const_tend (h : IsBlockExtraction p F L) (a : ℝ) :
    Tendsto (scaled p fun _ _ _ => a) (sure p c bound s) (𝓝 0) := by
  have h1 : Tendsto (fun j => a / p.scale j) atTop (𝓝 0) := h.1.1.1.const_div_atTop a
  exact h1.comp index_tend

/-- **Bridges.** -/
theorem bridge_reads (h : IsBlockExtraction p F L) (hc : c.Separable) {t a ε} (hr : requestAt c t = some (.bridge a ε)) :
    Reads p c bound s t := by
  rcases (sure p c bound s).eq_or_neBot with hbot | hne
  · exact reads_bot hbot t
  have hS := scales_tend (bound := bound) (s := s) h hc
  have hR := (sure_iff p c bound s).2 (real_sure (bound := bound) (s := s) h hc)
  obtain ⟨e0,h0⟩ := hR.exists
  obtain ⟨p0,z0,b0,s0,j0,g1,-,-,-,g2,-,g3,-⟩ := bridge_data h0 hr
  have hmem : S12.CoordinateKey.bridge t ∈ c.key.schema.first :=
    P881.key_mem (c := c) hr (by simp [requestCoordinates]) (by simp)
  have key : ∀ᶠ e in sure p c bound s, ∀ σ, ((lossAt c t σ (p.finite e.1 e.2.1) (p.scale e.1) e.2.2 : ℝ) =
      if s0 = σ then coordinate c (.bridge t) (finiteScales c (p.finite e.1 e.2.1) (p.scale e.1) e.2.2) * p.scale e.1 + 2 else 0) ∧
      (gainAt c t σ (p.finite e.1 e.2.1) (p.scale e.1) e.2.2 : ℝ) = 0 := by
    filter_upwards [hR, index_tend.eventually (h.1.1.1.eventually_gt_atTop 0)] with e e1 e2 σ
    obtain ⟨p1,b1,f1,-,f2,-,-,f3,f4⟩ := jump_event e1 hr rfl
    obtain ⟨p2,z2,b2,s2,j2,k1,-,-,-,k2,-,k3,-⟩ := bridge_data e1 hr
    obtain rfl : p1 = p2 := Option.some.inj (f1.symm.trans k1)
    obtain rfl : b1 = b2 := by rw [f2] at k2; simpa using k2
    have hs : s2 = s0 := side_eq e1 h0 hr k1 g1 (by rw [k2]; rfl) (by rw [g2]; rfl) k3 g3
    have h1 := f3 σ; have h2 := f4 σ
    rw [k3] at h1 h2
    simp only [Step.side, Step.increment, hs] at h1 h2
    have hv : mosaicFirstValue (p.finite e.1 e.2.1) (p.scale e.1) c.key.requests e.2.2 (.bridge t) = j2 := by
      simp only [mosaicFirstValue, k1, Option.bind_some, k2, List.head?_cons, Option.map_some, k3]
    have hcr : coordinate c (.bridge t) (finiteScales c (p.finite e.1 e.2.1) (p.scale e.1) e.2.2) = ((j2 : ℤ) : ℝ) / p.scale e.1 := by
      rw [coordinate_read hmem, ← hv]
    rw [hcr]
    constructor
    · split_ifs at h1 ⊢ with q
      · have : ((lossAt c t σ (p.finite e.1 e.2.1) (p.scale e.1) e.2.2 : ℕ) : ℤ) = j2 + 2 := by omega
        rw [Int.cast_natCast, div_mul_cancel₀ _ e2.ne']; exact_mod_cast this
      · exact_mod_cast h1
    · have : ((gainAt c t σ (p.finite e.1 e.2.1) (p.scale e.1) e.2.2 : ℕ) : ℤ) = 0 := by split_ifs at h2 <;> omega
      exact_mod_cast this
  refine ⟨fun σ => if s0 = σ then coordinate c (.bridge t) s else 0,0,fun σ => ⟨?_,?_⟩⟩
  · by_cases q : s0 = σ
    · simp only [q, ite_true]
      have := (((coordinate_continuous c (.bridge t)).tendsto s).comp hS).add (const_tend (c := c) (bound := bound) (s := s) h 2)
      rw [add_zero] at this
      refine this.congr' ?_
      filter_upwards [key, index_tend.eventually (h.1.1.1.eventually_gt_atTop 0)] with e e1 e2
      simp only [scaled, Function.comp, (e1 σ).1, q, ite_true]; field_simp
    · simp only [q, ite_false]
      refine tendsto_const_nhds.congr' (key.mono fun e e1 => ?_)
      simp only [scaled, (e1 σ).1, q, ite_false]; simp
  · refine tendsto_const_nhds.congr' (key.mono fun e e1 => ?_)
    simp only [scaled, (e1 σ).2]; simp
end

end CriticalFK.P2122
