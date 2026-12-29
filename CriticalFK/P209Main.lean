import CriticalFK.P209Disint
import CriticalFK.S10StatementsWalls

/-! P209: U6.2b. The enclosing parent of a side has adjacent mean, and its carpet in the side is the
asymmetric two-valued set of the side. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric LQGMetric
open IGBlueprint hiding Wall
open scoped ENNReal Classical

namespace CriticalFK.P209
open S10 P202

/-- The pieces of the parent are dense. -/
theorem nice_fill {J : AuxiliaryField} (hJ : Nice J) {p : Bool} {P : Wall} {t : Side} (hP : Occurs (walls p J) P)
    {O : Set Sph} (hO : IsOpen O) (hne : O.Nonempty) (hs : O ⊆ P.side t) : (O ∩ hol (walls p J) P t).Nonempty := by
  by_contra h
  have h1 : pt ⁻¹' O ⊆ (lyr J P t).trace ∩ points (sideWindow P t) := fun z hz =>
    ⟨(mem_trace hJ hP t).2 ⟨subset_closure (hs hz), fun h2 => h ⟨pt z, hz, h2⟩⟩, (mem_side hJ hP t).2 (hs hz)⟩
  obtain ⟨n, hn⟩ := exists_rp hO hne
  have h2 := (hO.preimage hcoe.continuous).measure_pos (volume : Measure ℂ) ⟨rationalPoint n, hn⟩
  exact h2.ne' (measure_mono_null h1 (hJ.null p P hP t))

/-- The set of the statement. -/
theorem cut_set {J : AuxiliaryField} (hJ : Nice J) {W P : Wall} (hW : Occurs (walls false J) W)
    (hP : Occurs (walls true J) P) {s t : Side} (hE : Enc (walls true J) W s P t) :
    (closure (W.side s) ∩ (sideCarpet (walls true J) P t ∪ W.loop.trace)) \ {pole} = pt '' (ld J s t W P).trace := by
  have hWv := valid_of (hJ.valid false) hW
  have hNC : ∀ V, Occurs (walls true J) V → NoCrossing W V := fun V hV => hJ.noCross W V hW hV
  have h1 := enc_trace (hJ.valid true) hWv hP hE hNC
  have h2 := closure_mono (enc_sub (hJ.valid true) hWv hP hE)
  rw [sideCarpet_eq (hJ.valid true) hP]
  ext x
  constructor
  · rintro ⟨⟨h3, h4⟩, h5⟩
    have h6 : x ∉ hol (walls true J) P t := h4.elim (fun h => h.2) fun h => disjoint_left.1 h1 h
    cases x using OnePoint.rec with
    | infty => exact absurd rfl h5
    | coe z => exact ⟨z, (ld_mem hJ hW hP hE).2 ⟨h3, h6⟩, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    have h3 := (ld_mem hJ hW hP hE).1 hz
    exact ⟨⟨h3.1, Or.inl ⟨h2 h3.1, h3.2⟩⟩, OnePoint.coe_ne_infty z⟩

/-- The parameters. -/
def prm (E : Bool → ℕ → Set Wall) (K K' j : ℕ) (i l : ℤ) (s t : Side) : Prm :=
  ⟨E false K, E true K', j, i * commonPeriod, l, s, t⟩

instance : Countable Side := by
  have : Function.Injective fun s : Side => (match s with | .left => true | .right => false) := by
    intro a b h; cases a <;> cases b <;> simp_all
  exact this.countable

theorem asy_same {J : AuxiliaryField} {W : Wall} (hW : W.Valid) (s : Side) (σ : ℝ) :
    asyW s σ (canon W, liftAtWall J W) = asymmetricLayer (sideWindow W s) (baseMean W s) σ (baseField J W s) := by
  have e : baseMean W s * heightGap = W.datum s := by
    unfold baseMean; exact div_mul_cancel₀ _ heightGap_pos'.ne'
  unfold asymmetricLayer baseField asyW
  rw [e]
  show asy (sw s (canon W)) (W.datum s) σ (restrictField (sw s (canon W)) (liftAtWall J W)) = _
  rw [sw_canon hW]

theorem U6_2b_of (h1 : CriticalFK.S10.U6_1a) (h2 : CriticalFK.S10.P6_1) : CriticalFK.S10.U6_2b := by
  obtain ⟨hb, hh, hl, hg, -⟩ := h2
  obtain ⟨G, hG⟩ := exists_gd h1 hb hh hl hg
  choose E hE hEf hEc using fun p => exists_canon_fin h1 hb hh p
  have a1 : ∀ᵐ J ∂auxiliaryLaw, ∀ (K K' j : ℕ) (i l : ℤ) (s t : Side) (n : ℕ), (J, n) ∈ Yy (prm E K K' j i l s t) →
      Fin' (prm E K K' j i l s t) ((canon (wl false (J, n)), LD (prm E K K' j i l s t) (J, n)), lf false (J, n)) := by
    refine ae_all_iff.2 fun K => ae_all_iff.2 fun K' => ae_all_iff.2 fun j => ae_all_iff.2 fun i => ae_all_iff.2 fun l =>
      ae_all_iff.2 fun s => ae_all_iff.2 fun t => ?_
    exact ae_on_sec (null_yy hb hh hG (θ := prm E K K' j i l s t) (hE false K) (hE true K'))
      (disint h1 hb hh hG (hE false K) (hE true K') (hEf false K) (hEf true K'))
  have a2 : ∀ᵐ J ∂auxiliaryLaw, ∀ p W, Occurs (walls p J) W → ∃ K, canon W ∈ E p K :=
    ae_all_iff.2 fun p => ae_walls hb hh p (R := fun _ W => ∃ K, canon W ∈ E p K)
      (fun J W V h => by rw [canon_eq h]) (hEc p)
  filter_upwards [a1, a2, hG.ae] with J b1 b2 hJG W hW s
  have hJ := hG.nice J hJG
  have hWv := valid_of (hJ.valid false) hW
  have hNC : ∀ V, Occurs (walls true J) V → NoCrossing W V := fun V hV => hJ.noCross W V hW hV
  constructor
  · obtain ⟨P, t, hP, hE'⟩ := exists_enc (s := s) (hJ.valid true) hWv (hJ.nonempty true)
      (fun P t hP O hO hne hs => nice_fill hJ hP hO hne hs) hNC
    exact ⟨P, t, (enc_iff (hJ.valid true) hWv hP).2 hE'⟩
  · intro P t hEP
    have hP : Occurs (walls true J) P := hEP.1
    have hE' := (enc_iff (hJ.valid true) hWv hP).1 hEP
    have hPv := valid_of (hJ.valid true) hP
    obtain ⟨n, hn, rfl⟩ := occurs_iff.1 hW
    obtain ⟨m, hm, rfl⟩ := occurs_iff.1 hP
    obtain ⟨j, hj⟩ := exists_rp (side_open hPv t.opp) (sides hPv t.opp).connA.nonempty
    obtain ⟨K, hK⟩ := b2 false _ hW
    obtain ⟨K', hK'⟩ := b2 true _ hP
    obtain ⟨i, hi⟩ := (gap_spec hJ hW hP).1
    have hR : Rl (prm E K K' j i (wl true (J, m)).level s t) J n m := ⟨hn, hm, hK, hK', hE', hj, hi, rfl⟩
    obtain ⟨σ, hσ, h3, h4⟩ := b1 K K' j i (wl true (J, m)).level s t n ⟨m, hR⟩
    refine ⟨σ, hσ, ?_, ?_⟩
    · rw [level_gap hJ hW hP t, hi]
      exact h3
    · rw [cut_set hJ hW hP hE']
      have h5 : (ld J s t (wl false (J, n)) (wl true (J, m))).trace =
          (asyW s σ (canon (wl false (J, n)), liftAtWall J (wl false (J, n)))).trace := by
        exact (congrArg Layer.trace (LD_eq hJ hR)).symm.trans h4
      rw [h5, asy_same hWv]

end CriticalFK.P209
