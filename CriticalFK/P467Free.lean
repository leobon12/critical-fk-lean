import CriticalFK.P467Fam
import CriticalFK.P452D1
import CriticalFK.P452Weight
import CriticalFK.P437Chain
import CriticalFK.P281Disk
import CriticalFK.P149BoundaryLaw

/-! P467, part 27: the chains of one side of a cut as chains of lengths (outer, trunk): the laws `Q (a,T)`; the two sides of the trunk; the disk of a bead. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P467
open S41

/-- (left, right) as (outer, trunk) for the side `s`. -/
def pr (s : Side) (p : ℝ × ℝ) : ℝ × ℝ := (co s p, co s.opp p)
theorem measurable_pr (s : Side) : Measurable (pr s) := (measurable_co s).prodMk (measurable_co s.opp)
theorem pr_pr (s : Side) (p : ℝ × ℝ) : pr s (pr s p) = p := by cases s <;> rfl

abbrev half' : Measure ℝ := volume.restrict (Ioi (0 : ℝ))

theorem quad_pr (s : Side) : MeasurePreserving (pr s) (volume.restrict quadrant) (volume.restrict quadrant) := by
  cases s
  · exact MeasurePreserving.id _
  · rw [P452.quad_prod]; exact Measure.measurePreserving_swap

theorem quad_int (s : Side) {F : ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) : ∫⁻ p in quadrant, F (pr s p) = ∫⁻ p in quadrant, F p := (quad_pr s).lintegral_comp hF

/-! ## The chain as a chain of lengths -/

def chn (s : Side) (l : Lns) : S42.LChain := RawChain.map (pr s) l
theorem measurable_chn (s : Side) : Measurable (chn s) := RawChain.measurable_map (measurable_pr s)
theorem outer_chn (s : Side) (l : Lns) : S42.outer (chn s l) = totL s l := by
  unfold S42.outer totL; refine tsum_congr fun k => ?_
  show ((l k).map _).elim 0 _ = _; cases l k <;> rfl
theorem trunk_chn (s : Side) (l : Lns) : S42.trunk (chn s l) = totL s.opp l := by
  unfold S42.trunk totL; refine tsum_congr fun k => ?_
  show ((l k).map _).elim 0 _ = _; cases l k <;> rfl

/-- The ordered chain of lengths. -/
def phi (s : Side) (y : Chain (Bead 2)) : Chain (ℝ × ℝ) := Chain.mk (chn s (lns (can s.opp y)))
theorem measurable_phi (s : Side) : Measurable (phi s) := Chain.measurable_mk.comp ((measurable_chn s).comp (measurable_lns.comp (measurable_can s.opp)))

/-- The total lengths of an ordered chain. -/
def tl : Chain (ℝ × ℝ) → ℝ × ℝ := Quotient.lift S42.lens fun _ _ h => P452.lens_same h
theorem measurable_tl : Measurable tl := fun B hB => (show MeasurableSet (S42.lens ⁻¹' B) from P452.measurable_lens hB)
theorem tl_mk (r : S42.LChain) : tl (Chain.mk r) = S42.lens r := rfl

theorem phi_eq (s : Side) {r : RawChain HField} (h : plainBeads 2 r ∈ T0 s.opp) : phi s (plainBeads 2 r) = Chain.mk (r.map fun h => pr s (sideLens 2 h)) := by
  obtain ⟨a, b⟩ := (mem_T0 s.opp r).1 h
  have e : chn s (lns (can s.opp (plainBeads 2 r))) = (cl (len 2 s.opp) r).map fun h => pr s (sideLens 2 h) := by
    rw [can_plain _ a]
    funext k
    show (((cl (len 2 s.opp) r k).map _).map _).map _ = (cl (len 2 s.opp) r k).map _
    cases hk : cl (len 2 s.opp) r k with
    | none => rfl
    | some q => simp only [Option.map_some]; rw [sl_nrm (cl_mem a hk)]
  unfold phi
  rw [e]
  exact P452.mk_eq.2 (P437.sameChain_map _ b.same_cl.symm)

theorem tl_phi (s : Side) {r : RawChain HField} (h : plainBeads 2 r ∈ T0 s.opp) : tl (phi s (plainBeads 2 r)) = ((chainLen 2 s r).toReal, (chainLen 2 s.opp r).toReal) := by
  unfold phi
  rw [tl_mk, S42.lens, outer_chn, trunk_chn, tot_can h, tot_can h]

/-! ## The chain with free lengths -/

theorem map_n3 (s : Side) : (beadLaw 2 (2 ^ 2 - 1)).map (fun h => pr s (sideLens 2 h)) = (volume.restrict quadrant).withDensity fun p => n3 p.1 p.2 := by
  obtain ⟨d1, d2, -⟩ := P280.Q3_density_of beadWeight (Or.inr rfl) 2 P280.near_two'
  rw [show beadWeight 2 = 2 ^ 2 - 1 by norm_num [beadWeight]] at d1 d2
  have h3 : beadDensity 2 (2 ^ 2 - 1) = fun p => n3 p.1 p.2 := by
    funext p; unfold n3; rw [show (2 : ℝ) ^ 2 - 1 = 3 by norm_num]
  rw [h3] at d1 d2
  have mn : Measurable fun p : ℝ × ℝ => n3 p.1 p.2 := Measure.measurable_rnDeriv _ _
  have e : (fun h => pr s (sideLens 2 h)) = pr s ∘ sideLens 2 := rfl
  rw [e, ← Measure.map_map (measurable_pr s) measurable_sl, d1]
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  rw [lintegral_map hF (measurable_pr s), lintegral_withDensity_eq_lintegral_mul _ mn (show Measurable fun a => F (pr s a) from hF.comp (measurable_pr s)), lintegral_withDensity_eq_lintegral_mul _ mn hF,
    ← quad_int s (mn.mul hF)]
  refine lintegral_congr_ae (d2.mono fun p hp => ?_)
  have hs : n3 (pr s p).1 (pr s p).2 = n3 p.1 p.2 := by
    cases s
    · rfl
    · exact hp.2.2
  show n3 p.1 p.2 * F (pr s p) = n3 (pr s p).1 (pr s p).2 * F (pr s p)
  rw [hs]

/-- `S42.Q10_D1` for both sides. -/
theorem free_side (s : Side) {F : Chain (ℝ × ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ r, F (Chain.mk (r.map fun h => pr s (sideLens 2 h))) ∂D1 = ∫⁻ r, F (Chain.mk r) ∂S42.freeChain n3 := by
  have mℓ : Measurable fun h : HField => pr s (sideLens 2 h) := (measurable_pr s).comp measurable_sl
  have d1 := map_n3 s
  obtain ⟨-, d2, -⟩ := P280.Q3_density_of beadWeight (Or.inr rfl) 2 P280.near_two'
  rw [show beadWeight 2 = 2 ^ 2 - 1 by norm_num [beadWeight]] at d2
  have h3 : beadDensity 2 (2 ^ 2 - 1) = fun p => n3 p.1 p.2 := by
    funext p; unfold n3; rw [show (2 : ℝ) ^ 2 - 1 = 3 by norm_num]
  rw [h3] at d2
  have sf := P280.bead_sf
  have sf' : SigmaFinite ((volume.restrict quadrant).withDensity fun p => n3 p.1 p.2) :=
    SigmaFinite.withDensity_of_ne_top (d2.mono fun p hp => hp.2.1.ne)
  let f : ℝ × HField → ℝ × (ℝ × ℝ) := Prod.map id fun h => pr s (sideLens 2 h)
  have mf : Measurable f := measurable_id.prodMap mℓ
  have e : ((volume.restrict (Ioi (0 : ℝ))).prod (beadLaw 2 (2 ^ 2 - 1))).map f =
      (volume.restrict (Ioi (0 : ℝ))).prod ((volume.restrict quadrant).withDensity fun p => n3 p.1 p.2) := by
    rw [← Measure.map_prod_map _ _ measurable_id mℓ, Measure.map_id, d1]
  have mF : Measurable fun r : S42.LChain => F (Chain.mk r) := hF.comp Chain.measurable_mk
  have mF' : Measurable fun r : RawChain HField => F (Chain.mk (r.map fun h => pr s (sideLens 2 h))) := mF.comp (RawChain.measurable_map mℓ)
  have key : ∀ u : ℝ, ∫⁻ r, F (Chain.mk ((upTo u r).map fun h => pr s (sideLens 2 h))) ∂chainLaw 2 1 = ∫⁻ r, F (Chain.mk (upTo u r)) ∂poissonSeq
      ((volume.restrict (Ioi (0 : ℝ))).prod ((volume.restrict quadrant).withDensity fun p => n3 p.1 p.2)) := fun u => by
    have h := P452.poisson_image _ _ mf e (F := fun r => F (Chain.mk (upTo u r))) (mF.comp (P452.measurable_upTo' u))
      fun r s hrs => congrArg F (P452.mk_same (P452.same_upTo u hrs))
    rw [← h]
    refine lintegral_congr fun r => ?_
    rw [← P452.upTo_map]; rfl
  have l1 : ∫⁻ r, F (Chain.mk (r.map fun h => pr s (sideLens 2 h))) ∂D1 =
      ∫⁻ u in Ioi 0, ∫⁻ r, F (Chain.mk ((upTo u r).map fun h => pr s (sideLens 2 h))) ∂chainLaw 2 1 := by
    unfold D1 chainUpTo
    rw [lintegral_map mF' P452.measurable_upTo]
    exact lintegral_prod (fun p : ℝ × RawChain HField => F (Chain.mk ((upTo p.1 p.2).map fun h => pr s (sideLens 2 h)))) (mF'.comp P452.measurable_upTo).aemeasurable
  have l2 : ∫⁻ r, F (Chain.mk r) ∂S42.freeChain n3 = ∫⁻ u in Ioi 0, ∫⁻ r, F (Chain.mk (upTo u r)) ∂poissonSeq
      ((volume.restrict (Ioi (0 : ℝ))).prod ((volume.restrict quadrant).withDensity fun p => n3 p.1 p.2)) := by
    unfold S42.freeChain
    rw [lintegral_map mF P452.measurable_upTo]
    exact lintegral_prod (fun p : ℝ × S42.LChain => F (Chain.mk (upTo p.1 p.2))) (mF.comp P452.measurable_upTo).aemeasurable
  rw [l1, l2]
  exact lintegral_congr key

variable {Q : ℝ × ℝ → Measure (Chain (ℝ × ℝ))}

theorem D1_law (hQ : S42.IsChainKernel n1 n3 Q) (s : Side) {G : ℝ × ℝ → ℝ≥0∞} {f : Chain (ℝ × ℝ) → ℝ≥0∞} (hG : Measurable G) (hf : Measurable f) :
    ∫⁻ r, G (tl (phi s (plainBeads 2 r))) * f (phi s (plainBeads 2 r)) ∂D1 = ∫⁻ p in quadrant, n1 p.1 p.2 * (G p * ∫⁻ y, f y ∂Q p) := by
  rw [← hQ.eq G f hG hf]
  refine Eq.trans ?_ (free_side s (F := fun y => G (tl y) * f y) ((hG.comp measurable_tl).mul hf))
  exact lintegral_congr_ae ((D1_good s.opp).mono fun r hr => by simp only [phi_eq s hr])

/-- **The chain with the length `T` of the bank `u`.** -/
theorem by_law (hQ : S42.IsChainKernel n1 n3 Q) (u s : Side) {H : ℝ × (ℝ × ℝ) → ℝ≥0∞} {f : Chain (ℝ × ℝ) → ℝ≥0∞} (hH : Measurable H) (hf : Measurable f) :
    ∫⁻ T in Ioi 0, ∫⁻ r, H (T, tl (phi s (plainBeads 2 r))) * f (phi s (plainBeads 2 r)) ∂chainBy 2 1 u T =
      ∫⁻ p in quadrant, n1 p.1 p.2 * (H (co u (pr s p), p) * ∫⁻ y, f y ∂Q p) := by
  have h := fam_chain u s.opp
  let G : ℝ × ℝ → ℝ≥0∞ := fun p => H (co u (pr s p), p)
  have mG : Measurable G := hH.comp (((measurable_co u).comp (measurable_pr s)).prodMk measurable_id)
  rw [← D1_law hQ s mG hf]
  refine Eq.trans ?_ (h.dis (fun y => G (tl (phi s y)) * f (phi s y)) ((mG.comp (measurable_tl.comp (measurable_phi s))).mul (hf.comp (measurable_phi s)))).symm
  refine lintegral_congr_ae ?_
  filter_upwards [h.ae_T (meas_T0 s.opp) h.good, ae_restrict_mem measurableSet_Ioi] with T h1 hT
  refine lintegral_congr_ae ?_
  filter_upwards [h1, h.tl T hT] with r h2 h3
  have : co u (pr s (tl (phi s (plainBeads 2 r)))) = T := by
    rw [tl_phi s h2]
    have e : pr s ((chainLen 2 s r).toReal, (chainLen 2 s.opp r).toReal) = ((chainLen 2 .left r).toReal, (chainLen 2 .right r).toReal) := by cases s <;> rfl
    have e2 : co u ((chainLen 2 .left r).toReal, (chainLen 2 .right r).toReal) = (chainLen 2 u r).toReal := by cases u <;> rfl
    rw [e, e2, h3.2, ENNReal.toReal_ofReal (le_of_lt hT)]
  simp only [G, this]

/-- The kernel times the mass. -/
def Pf (Q : ℝ × ℝ → Measure (Chain (ℝ × ℝ))) (f : Chain (ℝ × ℝ) → ℝ≥0∞) (p : ℝ × ℝ) : ℝ≥0∞ := n1 p.1 p.2 * ∫⁻ y, f y ∂Q p
theorem measurable_n1 : Measurable fun p : ℝ × ℝ => n1 p.1 p.2 := Measure.measurable_rnDeriv _ _
theorem measurable_Pf (hQ : S42.IsChainKernel n1 n3 Q) {f : Chain (ℝ × ℝ) → ℝ≥0∞} (hf : Measurable f) : Measurable (Pf Q f) :=
  measurable_n1.mul (P452.meas_test hQ.meas hf)

/-- An integral over the quadrant, the second variable first. -/
theorem quad_fub {F : ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) : ∫⁻ p in quadrant, F p = ∫⁻ T in Ioi 0, ∫⁻ a in Ioi 0, F (a, T) := by
  rw [P452.quad_prod]; exact lintegral_prod_symm' _ hF

/-- A function of one side after integration over the other side. -/
theorem other {K : ℝ → Measure (RawChain HField)} {D : Measure (RawChain HField)} {s t : Side} {W : ℝ} (h : Fam K D s t W) {Z : Type} [MeasurableSpace Z]
    {F : Z × Chain (Bead 2) → ℝ≥0∞} (hF : Measurable F) : ∃ U : ℝ × Z → ℝ≥0∞, Measurable U ∧ ∀ T, 0 < T → ∀ z, ∫⁻ r, F (z, plainBeads 2 r) ∂K T = U (T, z) := by
  obtain ⟨Q, _, ν, _, σ, w, mσ, mw, hr⟩ := h.rep
  refine ⟨fun x => ∫⁻ q, w (x.1, q) * F (x.2, plainBeads 2 (σ (x.1, q))) ∂ν, ?_, fun T hT z => ?_⟩
  · have m1 : Measurable fun z : (ℝ × Z) × Q => (z.1.1, z.2) := measurable_fst.fst.prodMk measurable_snd
    exact Measurable.lintegral_prod_right' (f := fun z : (ℝ × Z) × Q => w (z.1.1, z.2) * F (z.1.2, plainBeads 2 (σ (z.1.1, z.2))))
      ((mw.comp m1).mul (hF.comp (measurable_fst.snd.prodMk ((measurable_plainBeads 2).comp (mσ.comp m1)))))
  · exact hr T hT (fun r => F (z, plainBeads 2 r)) (hF.comp (measurable_prodMk_left.comp (measurable_plainBeads 2)))

/-- **(C1) for the lengths.** -/
theorem root_two (hQ : S42.IsChainKernel n1 n3 Q) {J : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞} {f f' : Chain (ℝ × ℝ) → ℝ≥0∞} (hJ : Measurable J) (hf : Measurable f) (hf' : Measurable f') :
    weldInt (chainBy 2 1 .right) (chainBy 2 1 .left) (fun r r' => J (tl (phi .left (plainBeads 2 r)), tl (phi .right (plainBeads 2 r'))) *
        (f (phi .left (plainBeads 2 r)) * f' (phi .right (plainBeads 2 r')))) =
      ∫⁻ T in Ioi 0, ∫⁻ b in Ioi 0, ∫⁻ a in Ioi 0, J ((a, T), (b, T)) * (Pf Q f (a, T) * Pf Q f' (b, T)) := by
  have F2 := fam_chain .left .left
  have mP := measurable_Pf hQ hf
  have mP' := measurable_Pf hQ hf'
  have m2 : Measurable fun x : (ℝ × ℝ) × Chain (Bead 2) => J (x.1, tl (phi .right x.2)) * f' (phi .right x.2) :=
    (hJ.comp (measurable_fst.prodMk (measurable_tl.comp ((measurable_phi _).comp measurable_snd)))).mul (hf'.comp ((measurable_phi _).comp measurable_snd))
  obtain ⟨U, mU, hU⟩ := other F2 m2
  let V : ℝ × (ℝ × ℝ) → ℝ≥0∞ := fun x => ∫⁻ a in Ioi 0, Pf Q f (a, x.1) * J ((a, x.1), x.2)
  have mV : Measurable V := by
    have m1 : Measurable fun z : (ℝ × (ℝ × ℝ)) × ℝ => (z.2, z.1.1) := measurable_snd.prodMk measurable_fst.fst
    exact Measurable.lintegral_prod_right' (f := fun z : (ℝ × (ℝ × ℝ)) × ℝ => Pf Q f (z.2, z.1.1) * J ((z.2, z.1.1), z.1.2))
      ((mP.comp m1).mul (hJ.comp (m1.prodMk measurable_fst.snd)))
  have s1 : weldInt (chainBy 2 1 .right) (chainBy 2 1 .left) (fun r r' => J (tl (phi .left (plainBeads 2 r)), tl (phi .right (plainBeads 2 r'))) *
        (f (phi .left (plainBeads 2 r)) * f' (phi .right (plainBeads 2 r')))) =
      ∫⁻ T in Ioi 0, ∫⁻ r, U (T, tl (phi .left (plainBeads 2 r))) * f (phi .left (plainBeads 2 r)) ∂chainBy 2 1 .right T := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun T hT => lintegral_congr fun r => ?_
    refine Eq.trans ?_ ((lintegral_mul_const _ (m2.comp (measurable_prodMk_left.comp (measurable_plainBeads 2)))).trans
      (congrArg (· * f (phi .left (plainBeads 2 r))) (hU T hT (tl (phi .left (plainBeads 2 r))))))
    exact lintegral_congr fun r' => by
      show J (tl (phi .left (plainBeads 2 r)), tl (phi .right (plainBeads 2 r'))) * (f (phi .left (plainBeads 2 r)) * f' (phi .right (plainBeads 2 r'))) =
        J (tl (phi .left (plainBeads 2 r)), tl (phi .right (plainBeads 2 r'))) * f' (phi .right (plainBeads 2 r')) * f (phi .left (plainBeads 2 r))
      ring
  have s2 : ∫⁻ p in quadrant, n1 p.1 p.2 * (U (co .right (pr .left p), p) * ∫⁻ y, f y ∂Q p) = ∫⁻ T in Ioi 0, ∫⁻ a in Ioi 0, Pf Q f (a, T) * U (T, (a, T)) := by
    have : ∀ p : ℝ × ℝ, n1 p.1 p.2 * (U (co .right (pr .left p), p) * ∫⁻ y, f y ∂Q p) = Pf Q f p * U (p.2, p) := fun p => by
      show _ * (U (p.2, p) * _) = _; unfold Pf; ring
    simp only [this]
    exact quad_fub (F := fun p => Pf Q f p * U (p.2, p)) (mP.mul (mU.comp (measurable_snd.prodMk measurable_id)))
  have s3 : ∫⁻ T in Ioi 0, ∫⁻ a in Ioi 0, Pf Q f (a, T) * U (T, (a, T)) =
      ∫⁻ T in Ioi 0, ∫⁻ r', V (T, tl (phi .right (plainBeads 2 r'))) * f' (phi .right (plainBeads 2 r')) ∂chainBy 2 1 .left T := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun T hT => ?_
    have := F2.sf T hT
    have mT : Measurable fun x : ℝ × RawChain HField => Pf Q f (x.1, T) * (J ((x.1, T), tl (phi .right (plainBeads 2 x.2))) * f' (phi .right (plainBeads 2 x.2))) :=
      (mP.comp (measurable_fst.prodMk measurable_const)).mul (m2.comp ((measurable_fst.prodMk measurable_const).prodMk ((measurable_plainBeads 2).comp measurable_snd)))
    have a1 : ∀ a : ℝ, Pf Q f (a, T) * U (T, (a, T)) = ∫⁻ r', Pf Q f (a, T) * (J ((a, T), tl (phi .right (plainBeads 2 r'))) * f' (phi .right (plainBeads 2 r'))) ∂chainBy 2 1 .left T := fun a => by
      exact (congrArg (Pf Q f (a, T) * ·) (hU T hT (a, T)).symm).trans (lintegral_const_mul _ (m2.comp (measurable_prodMk_left.comp (measurable_plainBeads 2)))).symm
    simp only [a1]
    rw [lintegral_lintegral_swap mT.aemeasurable]
    refine lintegral_congr fun r' => ?_
    have m3 : Measurable fun a : ℝ => Pf Q f (a, T) * J ((a, T), tl (phi .right (plainBeads 2 r'))) :=
      (mP.comp (measurable_id.prodMk measurable_const)).mul (hJ.comp ((measurable_id.prodMk measurable_const).prodMk measurable_const))
    refine Eq.trans ?_ (lintegral_mul_const _ m3)
    exact lintegral_congr fun a => by ring
  have s4 : ∫⁻ p in quadrant, n1 p.1 p.2 * (V (co .left (pr .right p), p) * ∫⁻ y, f' y ∂Q p) = ∫⁻ T in Ioi 0, ∫⁻ b in Ioi 0, Pf Q f' (b, T) * V (T, (b, T)) := by
    have : ∀ p : ℝ × ℝ, n1 p.1 p.2 * (V (co .left (pr .right p), p) * ∫⁻ y, f' y ∂Q p) = Pf Q f' p * V (p.2, p) := fun p => by
      show _ * (V (p.2, p) * _) = _; unfold Pf; ring
    simp only [this]
    exact quad_fub (F := fun p => Pf Q f' p * V (p.2, p)) (mP'.mul (mV.comp (measurable_snd.prodMk measurable_id)))
  rw [s1, by_law hQ .right .left mU hf, s2, s3, by_law hQ .left .right mV hf', s4]
  refine lintegral_congr fun T => lintegral_congr fun b => ?_
  have m3 : Measurable fun a : ℝ => Pf Q f (a, T) * J ((a, T), (b, T)) :=
    (mP.comp (measurable_id.prodMk measurable_const)).mul (hJ.comp ((measurable_id.prodMk measurable_const).prodMk measurable_const))
  refine (lintegral_const_mul _ m3).symm.trans (lintegral_congr fun a => ?_)
  ring

/-! ## The disk of a bead -/

/-- The length of the old side. -/
def ol (s : Side) (y : Chain (Bead 2)) : ℝ := (totL s (lns (can s.opp y))).toReal
theorem measurable_ol (s : Side) : Measurable (ol s) := ((measurable_totL s).comp (measurable_lns.comp (measurable_can s.opp))).ennreal_toReal

theorem disk_two (s : Side) {g : ℝ × ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ m in Ioi 0, ∫⁻ r, g (m, ol s (plainBeads 2 r)) ∂diskBy 2 2 s.opp m = ∫⁻ m in Ioi 0, ∫⁻ l in Ioi 0, ENNReal.ofReal ((l + m) ^ (-2 : ℝ)) * g (m, l) := by
  have h := fam_disk s.opp s.opp
  let F : Chain (Bead 2) → ℝ≥0∞ := fun y => g ((totL s.opp (lns (can s.opp y))).toReal, ol s y)
  have mF : Measurable F := hg.comp ((((measurable_totL s.opp).comp (measurable_lns.comp (measurable_can s.opp))).ennreal_toReal).prodMk (measurable_ol s))
  have e1 : ∫⁻ m in Ioi 0, ∫⁻ r, g (m, ol s (plainBeads 2 r)) ∂diskBy 2 2 s.opp m = ∫⁻ r, F (plainBeads 2 r) ∂D2.map RawChain.single := by
    rw [h.dis F mF]
    refine lintegral_congr_ae ?_
    filter_upwards [h.ae_T (meas_T0 s.opp) h.good, ae_restrict_mem measurableSet_Ioi] with T h1 hT
    refine lintegral_congr_ae ?_
    filter_upwards [h1, h.tl T hT] with r h2 h3
    simp only [F]
    rw [tot_can h2, h3.2, ENNReal.toReal_ofReal (le_of_lt hT)]
  have hw : Measurable fun p : ℝ × ℝ => ENNReal.ofReal ((p.1 + p.2) ^ (-2 : ℝ)) := P281.weight_meas
  have e2 : ∫⁻ r, F (plainBeads 2 r) ∂D2.map RawChain.single = ∫⁻ h, g (co s.opp (sideLens 2 h), co s (sideLens 2 h)) ∂D2 := by
    rw [lintegral_map (f := fun r => F (plainBeads 2 r)) (mF.comp (measurable_plainBeads 2)) measurable_single]
    refine lintegral_congr_ae ((ae_of_ae_map measurable_single.aemeasurable h.good).mono fun x hx => ?_)
    have c : ∀ a, chainLen 2 a (RawChain.single x) = len 2 a x := fun a => by
      unfold chainLen; rw [tsum_eq_single 0 fun n hn => by simp [RawChain.single, hn]]; simp [RawChain.single]
    simp only [F, ol]
    rw [tot_can hx, tot_can hx, c, c, co_sl, co_sl]
  have mg : Measurable fun p : ℝ × ℝ => g (co s.opp p, co s p) := hg.comp ((measurable_co _).prodMk (measurable_co _))
  have e3 : ∫⁻ h, g (co s.opp (sideLens 2 h), co s (sideLens 2 h)) ∂D2 = ∫⁻ p in quadrant, ENNReal.ofReal ((p.1 + p.2) ^ (-2 : ℝ)) * g (co s.opp p, co s p) := by
    have h2 : rho 2 = (volume.restrict quadrant).withDensity fun p => ENNReal.ofReal ((p.1 + p.2) ^ (-2 : ℝ)) := by
      rw [← map_sl (Or.inl rfl), P281.lens_law P149.local_chaos, withDensity_indicator P281.quadrant_meas]
    refine (lintegral_map (μ := D2) (f := fun p : ℝ × ℝ => g (co s.opp p, co s p)) mg measurable_sl).symm.trans ?_
    rw [show D2.map (sideLens 2) = rho 2 from map_sl (Or.inl rfl), h2]
    exact lintegral_withDensity_eq_lintegral_mul _ hw mg
  rw [e1, e2, e3]
  refine (quad_int s (hw.mul mg)).symm.trans ?_
  have e4 : ∀ p : ℝ × ℝ, ((fun p : ℝ × ℝ => ENNReal.ofReal ((p.1 + p.2) ^ (-2 : ℝ))) * fun p => g (co s.opp p, co s p)) (pr s p) = ENNReal.ofReal ((p.1 + p.2) ^ (-2 : ℝ)) * g (p.2, p.1) := fun p => by
    cases s
    · rfl
    · show ENNReal.ofReal ((p.2 + p.1) ^ (-2 : ℝ)) * g (p.2, p.1) = _; rw [add_comm]
  simp only [e4]
  exact quad_fub (F := fun p : ℝ × ℝ => ENNReal.ofReal ((p.1 + p.2) ^ (-2 : ℝ)) * g (p.2, p.1)) (hw.mul (hg.comp (measurable_snd.prodMk measurable_fst)))

end CriticalFK.P467
