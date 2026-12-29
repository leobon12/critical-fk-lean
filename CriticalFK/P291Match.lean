import CriticalFK.P291Bulk
import CriticalFK.P291Shift
import CriticalFK.P291Equal
import CriticalFK.P291Totals

/-! P291, part 10: `Q6_match` and `C1`. The general theorem `match_of` is for beads of weight `W` which are cut by a random curve
with an identity of laws; its other hypotheses are the finite lengths and areas of the bead and the shape of the curve. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open IGBlueprint.Lib.N5_3Fin (Good)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P291
open S41 MoT.S13V

/-! ## Total length of `D_2` -/

theorem ray_sub (s : Side) : s.ray ⊆ ({0}ᶜ : Set ℝ) := fun x hx h => by
  rw [mem_singleton_iff.1 h] at hx
  have : 0 < s.sign * 0 := hx
  simp at this

theorem len_pos {h : HField} (H : Nice h) (s : Side) : 0 < len 2 s h := by
  rw [len_bank]
  exact (bank_full H s isOpen_Ioi nonempty_Ioi subset_rfl).trans_le (measure_mono (subset_univ _))

theorem len_fin : ∀ᵐ h ∂D2, ∀ s, len 2 s h < ⊤ := by
  have hG : MeasurableSet {h : HField | ∀ s, len 2 s h < ⊤} := by
    have : {h : HField | ∀ s, len 2 s h < ⊤} = ⋂ s, {h | len 2 s h < ⊤} := by ext; simp
    rw [this]; exact MeasurableSet.iInter fun s => measurableSet_lt (measurable_len s) measurable_const
  refine (ae_map_iff (aemeasurable_beadOf 2 2) hG).2 ?_
  have h1 : ∀ᵐ ω ∂noise, cr (beadShape 2 2 ω) univ < ⊤ := by
    filter_upwards [((P281.lim_of P149.local_chaos).2.1 2 (Or.inr rfl)).2.2, P281.strip_shape_two] with ω h1 h2
    have h3 : S04.shapePerimeter 2 ω = cr (beadShape 2 2 ω) univ := by
      have e : cr (beadShape 2 2 ω) = S04.boundaryCritical hWin {0}ᶜ (chg 2 hWin Complex.log (S04.stripShape 2 ω)) := by rw [← h2]; rfl
      unfold S04.shapePerimeter S04.stripLengthInitial S04.stripBoundaryCritical
      rw [ite_eq_left rfl, Measure.map_apply P90.measurable_stripBoundary MeasurableSet.univ, preimage_univ, e]
    rw [← h3]; exact h1.2.2.2
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := noise) (ν := S41.heightLaw (wedgeDrift 2 2))).ae (h1.and (ae_shift 2))] with q hq s
  have h2 := hq.2 q.2
  show len 2 s (beadOf 2 (wedgeDrift 2 2) 2 (q.1, q.2)) < ⊤
  rw [h2]
  unfold len
  rw [lenM_two, cr_shift]
  simp only [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((measure_mono (subset_univ _)).trans_lt hq.1))

/-! ## One cut -/

/-- Deterministic: what makes a cut good. -/
theorem good_cut {G : Set HField} (hG : Inv G) {p : Cut} (hs : GoodShape p.2) (hf : Fine p.1) (hlen : ∀ s, len 2 s p.1 < ⊤)
    (ha : 0 < S41.area 2 p.1 univ ∧ S41.area 2 p.1 univ < ⊤) (hn : S01.criticalChaos p.1 p.2.finiteTrace = 0 ∧ cr p.1 p.2.realTrace = 0)
    (h1 : Even G p) (h2 : ∀ ρ ∈ fam, Even G (p.1 + regular hWin (pote ρ), p.2)) : GoodCut 2 p := by
  obtain ⟨s1, s2, -, s3, s4⟩ := hs
  have hc : Good p.2 := ⟨s1, s2⟩
  refine ⟨s1, s2, (s4 p.1).1, fun d hd => ⟨(s4 p.1).2 d hd, ?_⟩⟩
  have hl : ∀ s, Lst p s (d s) := fun s => lst hc s3 (hd s)
  have hN : ∀ s m l g, (d s).out m = some (l, g) → Nice g := fun s m l g e => hG.nice _ ((h1 d hd).1 s m _ e)
  have hg : ∀ s m l g, (d s).out m = some (l, g) → g = chg 2 hWin (localCoord ((d s).piece m).F) p.1 := fun s m l g e => by
    rw [← (hl s).fld m (by rw [e]; rfl), fieldAt_eq e]
  have hq : ∀ s m l g, (d s).out m = some (l, g) → PieceOn p.2 s ((d s).piece m) := fun s m l g e => (hl s).piece m (by rw [e]; rfl)
  exact
    { seam := seam_ok hG hc s3 h1 h2 hd
      outer := fun s m l' g e l h c hr B hB hm => by
        obtain ⟨-, -, rfl, -⟩ := raw_some hr
        have k := hN s m l' g e
        rw [hg s m l' g e] at k ⊢
        exact outer_rule (hq s m l' g e) hf.nice.cg k.cg hB hm
      contact := fun i l h c hr => by
        obtain ⟨-, -, rfl, rfl⟩ := raw_some hr
        refine ⟨?_, fun s => ⟨len_pos hf.nice s, hlen s⟩⟩
        rw [lenM_two, Measure.smul_apply, smul_eq_mul, hn.2, mul_zero]
      null := fun i l h c hr => by
        obtain ⟨-, -, -, rfl⟩ := raw_some hr
        exact s3
      area := fun s m l' g e l h c hr B hB hm => by
        obtain ⟨-, -, rfl, -⟩ := raw_some hr
        rw [hg s m l' g e, area_two, area_two]
        exact (ag_chart (piece_conf (hq s m l' g e)) hf.ag).2 B hB hm
      lost := fun i l h c hr => by
        obtain ⟨-, -, rfl, rfl⟩ := raw_some hr
        exact ⟨by rw [area_two]; exact hn.1, ha⟩
      diffuse := fun s m l' g e t =>
        ⟨fun x => bank_atom (hN s m l' g e) t x, fun B hB hO hBn => bank_full (hN s m l' g e) t hO hBn hB⟩ }

/-! ## Almost every cut -/

/-- Adding a potential keeps the null sets of the law of (bead, curve). -/
theorem quasi_shift (W : ℝ) (μ : Measure Curve) [SFinite μ] (ρ : HTest) :
    Measure.QuasiMeasurePreserving (fun p : HField × Curve => (p.1 + regular hWin (pote ρ), p.2)) ((beadLaw 2 W).prod μ) ((beadLaw 2 W).prod μ) := by
  have h1 : Measure.QuasiMeasurePreserving (fun h : HField => h + regular hWin (pote ρ)) (beadLaw 2 W) (beadLaw 2 W) :=
    ⟨measurable_reg _, Measure.AbsolutelyContinuous.mk fun A hA h0 => by
      rw [Measure.map_apply (measurable_reg _) hA]; exact bead_shift W ρ h0⟩
  exact S34J1.quasi_prod h1 (Measure.QuasiMeasurePreserving.id μ)

/-- **Matching from an identity of laws**, for beads of weight `W` and any curve. -/
theorem match_of {W : ℝ} {μ : Measure Curve} [SFinite μ] {K K' : ℝ → Measure (RawChain HField)} {G : Set HField} (hG : Inv G)
    (hI : CutIdentity (beadLaw 2 W) μ K K') (hK : TrunkLen G .right K) (hK' : TrunkLen G .left K')
    (hlen : ∀ᵐ h ∂beadLaw 2 W, ∀ s, len 2 s h < ⊤) (ha : ∀ᵐ h ∂beadLaw 2 W, 0 < S41.area 2 h univ ∧ S41.area 2 h univ < ⊤)
    (hs : ∀ᵐ c ∂μ, GoodShape c) (hz : ∀ z ∈ H, ∀ᵐ c ∂μ, z ∉ c.finiteTrace) (hx : ∀ x : ℝ, x ≠ 0 → ∀ᵐ c ∂μ, x ∉ c.realTrace) :
    ∀ᵐ p ∂(beadLaw 2 W).prod μ, GoodCut 2 p := by
  obtain ⟨A, -, a2, a3, -, -⟩ := exists_fine W
  have q1 : Measure.QuasiMeasurePreserving (Prod.fst : HField × Curve → HField) ((beadLaw 2 W).prod μ) (beadLaw 2 W) :=
    Measure.quasiMeasurePreserving_fst
  have q2 : Measure.QuasiMeasurePreserving (Prod.snd : HField × Curve → Curve) ((beadLaw 2 W).prod μ) μ := Measure.quasiMeasurePreserving_snd
  have h1 : ∀ᵐ p ∂(beadLaw 2 W).prod μ, Even G p := by
    filter_upwards [sides_ok hG hI hK hK', q2.ae hs] with p k1 k2 using even_of hG ⟨k2.1, k2.2.1⟩ k1
  have h2 : ∀ᵐ p ∂(beadLaw 2 W).prod μ, ∀ ρ ∈ fam, Even G (p.1 + regular hWin (pote ρ), p.2) :=
    (ae_ball_iff fam_countable).2 fun ρ _ => (quasi_shift W μ ρ).ae h1
  filter_upwards [h1, h2, q1.ae (a3.and (hlen.and ha)), q2.ae hs, curve_null hz hx] with p k1 k2 k3 k4 k5
  exact good_cut hG k4 (a2 _ k3.1) k3.2.1 k3.2.2 k5 k1 k2

theorem exists_inv (W : ℝ) : ∃ G : Set HField, Inv G ∧ ∀ᵐ h ∂beadLaw 2 W, h ∈ G := by
  obtain ⟨G, g1, g2, g3, g4, g5⟩ := exists_fine W
  exact ⟨G, ⟨g1, fun h hh => (g2 h hh).nice, g4, g5⟩, g3⟩

theorem trunk_two : trunkLaw 2 = adjLaw 4 (-1) (-1) := by
  unfold trunkLaw; norm_num [chainWeight]

/-- **`Q6_match`** from the law identity `Q6_law`, the lengths of the chains and the geometry of the trunk. -/
theorem Q6_match_of (h1 : CriticalFK.S41.Q6_law) (h2 : CriticalFK.S41.Q3_chain) (h3 : CriticalFK.S41.Q5_geometry) :
    CriticalFK.S41.Q6_match := by
  obtain ⟨G, hG, ha⟩ := exists_inv 3
  have hF : Force (-1) := Or.inr rfl
  have hP : IsProbabilityMeasure (trunkLaw 2) := by rw [trunk_two]; exact h3.2.2.2 _ _ hF hF
  have hs : ∀ᵐ c ∂trunkLaw 2, GoodShape c := by rw [trunk_two]; exact (h3.1 _ _ hF hF).mono fun c hc => hc.2
  have hm := line_miss (l := -1) (r := -1) (by norm_num) (by norm_num)
  rw [← trunk_two] at hm
  exact match_of hG h1 (trunk_one h2 hG ha .right) (trunk_one h2 hG ha .left) len_fin area_fin hs hm.1 hm.2

/-- **(C1)**. -/
theorem C1_of (h1 : CriticalFK.S41.Q6_law) (h2 : CriticalFK.S41.Q3_chain) (h3 : CriticalFK.S41.Q5_geometry) : CriticalFK.S41.C1 :=
  ⟨h1, Q6_match_of h1 h2 h3⟩

#print axioms Q6_match_of
#print axioms C1_of

end CriticalFK.P291
