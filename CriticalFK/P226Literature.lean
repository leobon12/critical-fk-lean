import CriticalFK.S11DefsMatching
import IGBlueprint.Lib.N6_4Sup
import IGBlueprint.Lib.N47_3FinCrv

/-! The maximal-common-prefix step in the proof of Proposition 6.13,
paper pp. 105–106. The source is that proof's first-divergence argument.
The compactness argument is already proved in `IGBlueprint.Lib.N6_4`;
here it is adapted to the exact unparametrized prefixes used by S11.
No finiteness of the contact set or excursions is assumed.

This is the deterministic assembly after strict continuation has been
established. It does not supply the geometric/probabilistic continuation.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped Classical

namespace CriticalFK.P226

theorem prefix_start_eq {a c : Curve} (h : a.Prefix c) : a.start = c.start := by
  obtain ⟨t, _, rfl⟩ := h
  exact N47_3Fin.run_part_zero c 0 t

theorem prefix_trace_subset {a c : Curve} (h : a.Prefix c) : a.trace ⊆ c.trace := by
  obtain ⟨t, ht, rfl⟩ := h
  rw [N47_3Fin.trace_part c le_rfl ht.1 ht.2]
  exact image_mono (Icc_subset_Icc_right ht.2)

theorem prefix_eq_of_finish_eq {a c : Curve} (hc : c.Simple)
    (h : a.Prefix c) (he : a.finish = c.finish) : a = c := by
  obtain ⟨t, ht, rfl⟩ := h
  rw [N47_3Fin.run_part_one] at he
  have ht1 : t = 1 := hc ht unitInterval.one_mem he
  rw [ht1, N1_1.part_zero_one]

theorem positive_prefix_parameter {c : Curve} {t : ℝ} (ht : t ∈ unitInterval)
    (hn : (c.part 0 t).Nontrivial) : 0 < t := by
  apply lt_of_le_of_ne ht.1
  intro hzero
  rw [← hzero] at hn
  change (c.part 0 0).trace.Nontrivial at hn
  rw [N47_3Fin.trace_part c le_rfl le_rfl zero_le_one, Icc_self, image_singleton] at hn
  exact Set.not_nontrivial_singleton hn

theorem part_nontrivial {c : Curve} (hc : c.Simple) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) : (c.part s t).Nontrivial := by
  change (c.part s t).trace.Nontrivial
  rw [N47_3Fin.trace_part c hs hst.le ht]
  refine ⟨c.run s, ⟨s, ⟨le_rfl, hst.le⟩, rfl⟩,
    c.run t, ⟨t, ⟨hst.le, le_rfl⟩, rfl⟩, ?_⟩
  exact fun he => hst.ne (hc ⟨hs, hst.le.trans ht⟩ ⟨hs.trans hst.le, ht⟩ he)

theorem proper_part {c : Curve} (hc : c.Simple) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) : c.part 0 t ≠ c := by
  intro he
  have hf := congrArg Curve.finish he
  rw [N47_3Fin.run_part_one] at hf
  exact ht.2.ne (hc (Ioo_subset_Icc_self ht) unitInterval.one_mem hf)

/-- A strict prefix is strictly earlier in the canonical clock of a simple
curve. This uses trace inclusion, not an assumed affine reparametrization. -/
theorem strict_prefix_parameter {c : Curve} (hc : c.Simple) {t b : ℝ}
    (ht : t ∈ unitInterval) (hb : b ∈ unitInterval)
    (h : (c.part 0 t).StrictPrefix (c.part 0 b)) : t < b := by
  have hm : c.run t ∈ (c.part 0 t).trace := by
    rw [N47_3Fin.trace_part c le_rfl ht.1 ht.2]
    exact ⟨t, ⟨ht.1, le_rfl⟩, rfl⟩
  have hm' := prefix_trace_subset h.1 hm
  rw [N47_3Fin.trace_part c le_rfl hb.1 hb.2] at hm'
  obtain ⟨r, hr, he⟩ := hm'
  have hrt : r = t := hc ⟨hr.1, hr.2.trans hb.2⟩ ht he
  have htb : t ≤ b := hrt ▸ hr.2
  exact lt_of_le_of_ne htb (fun he => h.2 (congrArg (c.part 0) he))

/-- The exact deterministic form needed after the proposed repaired
continuation: a positive common prefix, common terminal point, and strict
extension of every proper common prefix imply equality. -/
def PrefixExtensionAssembly : Prop :=
  ∀ c d : Curve, c.Simple → d.Simple → c.finish = d.finish →
    S11.CommonIncoming c d →
    (∀ a : Curve, a.Nontrivial → a.Prefix c → a.Prefix d → a ≠ c → a ≠ d →
      ∃ b : Curve, a.StrictPrefix b ∧ b.Prefix c ∧ b.Prefix d) → c = d

theorem PrefixExtensionAssembly_of : PrefixExtensionAssembly := by
  intro c d hc hd hend hin hgrow
  by_cases hcd : c = d
  · exact hcd
  obtain ⟨a, ha, hap, haq⟩ := hin
  have hstart : c.start = d.start := (prefix_start_eq hap).symm.trans (prefix_start_eq haq)
  have hanec : a ≠ c := by
    intro he
    subst a
    exact hcd (prefix_eq_of_finish_eq hd haq hend)
  have haned : a ≠ d := by
    intro he
    subst a
    exact hcd (prefix_eq_of_finish_eq hc hap hend.symm).symm
  obtain ⟨t₀, ht₀, hec⟩ := hap
  obtain ⟨s₀, hs₀, hed⟩ := haq
  have ht₀pos : 0 < t₀ := positive_prefix_parameter ht₀ (hec ▸ ha)
  have hs₀pos : 0 < s₀ := positive_prefix_parameter hs₀ (hed ▸ ha)
  have ht₀lt : t₀ < 1 := lt_of_le_of_ne ht₀.2 (by
    intro he
    exact hanec (hec.symm.trans (he ▸ N1_1.part_zero_one c)))
  have hs₀lt : s₀ < 1 := lt_of_le_of_ne hs₀.2 (by
    intro he
    exact haned (hed.symm.trans (he ▸ N1_1.part_zero_one d)))
  apply N6_4.eq_of_prefix_growth hc hd hstart hend
    ⟨t₀, ⟨ht₀pos, ht₀lt⟩, s₀, ⟨hs₀pos, hs₀lt⟩, hec.trans hed.symm⟩
  intro t ht s hs he
  have hn := part_nontrivial hc (s := 0) le_rfl ht.1 ht.2.le
  have hap' : (c.part 0 t).Prefix c := ⟨t, Ioo_subset_Icc_self ht, rfl⟩
  have haq' : (c.part 0 t).Prefix d := ⟨s, Ioo_subset_Icc_self hs, he.symm⟩
  have haneq : c.part 0 t ≠ d := by rw [he]; exact proper_part hd hs
  obtain ⟨b, hab, hbc, hbd⟩ := hgrow (c.part 0 t) hn hap' haq' (proper_part hc ht) haneq
  obtain ⟨r, hr, her⟩ := hbc
  obtain ⟨r', hr', her'⟩ := hbd
  have htr : t < r := strict_prefix_parameter hc (Ioo_subset_Icc_self ht) hr (her ▸ hab)
  have hsr : s < r' := strict_prefix_parameter hd (Ioo_subset_Icc_self hs) hr' (by
    rw [← he, her']; exact hab)
  exact ⟨r, r', htr, hr.2, hsr, hr'.2, her.trans her'.symm⟩

#print axioms PrefixExtensionAssembly_of

theorem commonIncoming_start {c d : Curve} (h : S11.CommonIncoming c d) :
    c.start = d.start := by
  obtain ⟨a, _, hc, hd⟩ := h
  exact (prefix_start_eq hc).symm.trans (prefix_start_eq hd)

theorem commonTerminal_finish {c d : Curve} (h : S11.CommonTerminal c d) :
    c.finish = d.finish := by
  obtain ⟨a, _, hc, hd⟩ := h
  have he := (prefix_start_eq hc).symm.trans (prefix_start_eq hd)
  change (c.part 1 0).start = (d.part 1 0).start at he
  rw [N47_3Fin.run_part_zero, N47_3Fin.run_part_zero] at he
  exact he

theorem matching_endpoints {U D V : Window} {f g : SphereMap} {p q : Curve}
    {s t u v : ℝ} (hm : S11.MatchingPortions U D V f g p q s t u v) :
    (p.part s t).start = (q.part u v).start ∧
      (p.part s t).finish = (q.part u v).finish := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hin, hout, _⟩ := hm
  constructor
  · rcases hin with hin | ⟨rfl, rfl, he⟩
    · exact commonIncoming_start hin
    · rw [N47_3Fin.run_part_zero, N47_3Fin.run_part_zero]
      exact he
  · rcases hout with hout | ⟨rfl, rfl, he⟩
    · exact commonTerminal_finish hout
    · rw [N47_3Fin.run_part_one, N47_3Fin.run_part_one]
      exact he

/-- In the marker case, the actual matching contract supplies the positive
common prefix and terminal point used by the compactness assembly. The
strict-growth premise here is explicit and remains to be established for
the ordinary marginal paths; this lemma is not `S11.P6_13_markers`. -/
theorem matching_eq_of_extension {U D V : Window} {f g : SphereMap} {p q : Curve}
    {s t u v : ℝ} (hp : p.Simple) (hq : q.Simple)
    (hm : S11.MatchingPortions U D V f g p q s t u v)
    (hsource : ¬ (s = 0 ∧ u = 0))
    (hgrow : ∀ a : Curve, a.Nontrivial → a.Prefix (p.part s t) →
      a.Prefix (q.part u v) → a ≠ p.part s t → a ≠ q.part u v →
      ∃ b : Curve, a.StrictPrefix b ∧ b.Prefix (p.part s t) ∧
        b.Prefix (q.part u v)) : p.part s t = q.part u v := by
  have hend := (matching_endpoints hm).2
  obtain ⟨hs, hst, ht, hu, huv, hv, _, _, _, hin, _⟩ := hm
  apply PrefixExtensionAssembly_of _ _
    (N4_5B.simple_part hp hs hst ht) (N4_5B.simple_part hq hu huv hv) hend
  · rcases hin with hin | ⟨hs, hu, _⟩
    · exact hin
    · exact (hsource ⟨hs, hu⟩).elim
  · exact hgrow

#print axioms matching_eq_of_extension

end CriticalFK.P226
