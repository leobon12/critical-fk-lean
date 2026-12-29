import CriticalFK.P223Share
import CriticalFK.P223CoupleQ
import CriticalFK.P223Finite
import CriticalFK.S11StatementsTargets

/-! P223: **U6.sourcePools-geometric**. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open IGBlueprint hiding Wall
open scoped ENNReal Classical
namespace CriticalFK.P223
open S10 S11 S04

theorem finite_of_key {ι K S : Type} {I : Set ι} {k : ι → K} {f : ι → S} (h : (k '' I).Finite)
    (hf : ∀ i ∈ I, ∀ j ∈ I, k i = k j → f i = f j) : (f '' I).Finite := by
  rcases I.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · simp
  have : Nonempty ι := ⟨i₀⟩
  choose! g hg using fun (x : K) (hx : x ∈ k '' I) => hx
  refine (h.image fun x => f (g x)).subset ?_
  rintro _ ⟨i, hi, rfl⟩
  have h1 := hg (k i) ⟨i, hi, rfl⟩
  exact ⟨k i, ⟨i, hi, rfl⟩, hf _ h1.1 _ hi h1.2⟩

theorem exists_windows {K : Set ℂ} {U : Window} (hK : IsCompact K) (hU : K ⊆ points U) : ∃ V W : Window, K ⊆ points V ∧
    IsCompact (closure (points V)) ∧ Margin V W U := by
  obtain ⟨A, hA, h1, h2⟩ := exists_compact_between hK U.isOpen hU
  obtain ⟨B, hB, h3, h4⟩ := exists_compact_between hA U.isOpen h2
  have e : ∀ S : Set ℂ, points (win S) = interior S := fun S => rfl
  have cA : closure (points (win A)) ⊆ A := closure_minimal interior_subset hA.isClosed
  have cB' : closure (points (win B)) ⊆ B := closure_minimal interior_subset hB.isClosed
  exact ⟨win A, win B, h1, hA.of_isClosed_subset isClosed_closure cA, cA.trans h3, cB'.trans h4⟩

variable {d : DepthReader} {L : LiftFamily} {U : Window} {p q : Sph} {K : Set ℂ} {P : Measure ComparisonBase}

theorem ae_baseOK (h1 : U6_1a) (hb : U6_1b) (hh : U6_1h) (hu : U4_2_local_chaos) (hl : L4_4_limit)
    (hLg : ∀ᵐ J ∂auxiliaryLaw, LiftGood L J) {κ : Kernel (LocalAuxiliaryField U) ExtensionArray} (hκ : ConditionalMarginals U κ)
    (hPκ : P.map ComparisonBase.scalar = copiesLaw U κ) (hP : ComparisonLaw d K U p q P) : ∀ᵐ b ∂P, BaseOK d L U p q b := by
  obtain ⟨-, -, -, h3, h4⟩ := hP
  have a1 : ∀ᵐ b ∂P, ∀ s, GoodJ (b.scalar s) ∧ LiftGood L (b.scalar s) :=
    ae_of_ae_map measurable_scalars.aemeasurable (by
      rw [hPκ]; exact ae_copies_all hκ ((ae_goodJ h1 hb hh).and hLg))
  have a2 : ∀ᵐ b ∂P, ∀ s n, Present d b s n → GoodDisk (b.quantum s n).disk := ae_all_iff.2 fun s => ae_all_iff.2 fun n =>
    ae_imp_of_ae_restrict (ae_good hu hl (h4 s n))
  filter_upwards [a1, a2, h3] with b b1 b2 b3
  exact ⟨⟨fun s => (b1 s).1, fun s => (b1 s).2⟩, b3.1, b3.2.1, b3.2.2, b2⟩

theorem locally_coupled {V W : Window} (hKV : K ⊆ points V) (hM : Margin V W U) {w : ComparisonSample}
    (hb : BaseOK d L U p q w.1) (hc : Coupled (onSphere V) (Prs d L) (Eq₁ d L U) (Eq₂ d L V) w)
    (hf : (keys d L V W p q w.1.scalar).Finite) : LocallyCoupledEndpoints d w K V U := by
  have hpr : ∀ s n, Present d w.1 s n → Prs d L w.1 (s, n) := fun s n h => (present_iff hb.gb (s, n)).1 h
  have hsl : ∀ s n, Prs d L w.1 (s, n) → slotCaller d w.1 s n = rd d L w.1 (s, n) := fun s n h => slot_eq (i := (s, n)) hb.gb h.1
  refine ⟨⟨W, hM, ?_⟩, fun s n t m h1 h2 h3 h4 => ?_⟩
  · let Q : Slot → Prop := fun i => Present d w.1 i.1 i.2 ∧ CrossingCaller (slotCaller d w.1 i.1 i.2) K (points W) ∧
      sourcePoint w i.1 i.2 ∈ onSphere V
    have hP : ∀ i, Q i → Prs d L w.1 i := fun i hi => hpr i.1 i.2 hi.1
    have hV : ∀ i, Q i → sourcePoint w i.1 i.2 ∈ onSphere V := fun i hi => hi.2.2
    have hI : ∀ i, Q i → Eq₂ d L V w.1 i i := fun i hi => hc.meets i (hP i hi) (hV i hi)
    have hk : ((fun i => key V (rd d L w.1 i)) '' {i | Q i}).Finite := by
      refine hf.subset ?_
      rintro _ ⟨i, hi, rfl⟩
      have hp := hP i hi
      have h2 : CrossingCaller (rd d L w.1 i) K (points W) := by
        have h := hi.2.1; rwa [hsl i.1 i.2 hp] at h
      have hA : Act d L V W p q w.1.scalar (i.1, w.1.roots i.1, i.2) :=
        ⟨hb.ring i.1, hp.1, ⟨h2.1.mono (inter_subset_inter_right _ hKV),
          h2.2.1.mono (inter_subset_inter_right _ hKV)⟩, h2.2.2⟩
      exact ⟨(i.1, w.1.roots i.1, i.2), hA, rfl⟩
    have hS : ((fun i : Slot => sourcePoint w i.1 i.2) '' {i | Q i}).Finite := finite_of_key hk fun i hi j hj h => by
      have h2 : Eq₂ d L V w.1 i j := ⟨(hI i hi).1, (hI j hj).1, (hI i hi).2.2.1, h⟩
      exact hc.near i j h2 (hV i hi) (hV j hj)
    refine ⟨hS.toFinset, fun s n h1 h2 h3 => hS.mem_toFinset.2 ⟨(s, n), ⟨h1, h2, h3⟩, rfl⟩⟩
  · have p1 := hpr s n h1
    have p2 := hpr t m h2
    rw [hsl s n p1] at h3 h4
    rw [hsl t m p2] at h4
    obtain ⟨e1, e2⟩ := hc.same (s, n) (t, m) ⟨p1, p2, h3, h4⟩
    exact ⟨e1, congrArg range (funext e2)⟩

/-- **U6.sourcePools-geometric**, pp. 101–102. -/
theorem U6_sourcePools_geometric_of (h1 : S11.P6_11) (ha : S10.U6_1a) (hb : S10.U6_1b) (hh : S10.U6_1h)
    (hf : S10.U6_1f_measurability) (hu : S04.U4_2_local_chaos) (hl : S04.L4_4_limit) : S11.U6_sourcePools_geometric := by
  intro d hd K U p q P hP
  have hs : CallerFamilyMeasurable := ha.1.2
  obtain ⟨L, hL, hLg⟩ := exists_liftFamily hb hh hf
  have hPp : IsProbabilityMeasure P := hP.1
  obtain ⟨hK, hKU, hpq, hp, hq⟩ := hP.2.1
  obtain ⟨κ, hκ, hPκ⟩ := hP.2.2.1
  obtain ⟨V, W, hKV, hVc, hM⟩ := exists_windows hK hKU
  have hWU : W ≤ U := fun x hx => hM.2 (subset_closure hx)
  have hVU : V ≤ U := fun x hx => hWU (hM.1 (subset_closure hx))
  have hB := ae_baseOK ha hb hh hu hl hLg hκ hPκ hP
  have hF : ∀ᵐ b ∂P, HasRings p q b.scalar → (keys d L V W p q b.scalar).Finite :=
    ae_of_ae_map measurable_scalars.aemeasurable (by
      rw [hPκ]; exact ae_finite h1 ha hb hh hf hd hs hL hLg hVc hM.1 hWU hpq hp hq hκ)
  obtain ⟨Q, q1, q2, q3⟩ := coupling (V := onSphere V) (Pr := Prs d L) (R₁ := Eq₁ d L U) (R₂ := Eq₂ d L V) P
    (open_on V).measurableSet (meas_prs hs hh hL) (meas_eq₁ hs hh hL) (meas_eq₂ hs hh hL) (hB.mono fun b h => shares h hVU)
  refine ⟨V, hKV, fun x hx => hWU (hM.1 hx), Q, q1, q2, ?_⟩
  have hQ : ∀ᵐ w ∂Q, BaseOK d L U p q w.1 ∧ (HasRings p q w.1.scalar → (keys d L V W p q w.1.scalar).Finite) :=
    ae_of_ae_map measurable_fst.aemeasurable (by rw [q2.1]; exact hB.and hF)
  filter_upwards [q3, hQ] with w c hw
  exact locally_coupled hKV hM hw.1 c (hw.2 fun s => ⟨_, hw.1.ring s⟩)

end CriticalFK.P223
