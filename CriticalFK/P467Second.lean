import CriticalFK.P467Free
import CriticalFK.P467NodeB
import CriticalFK.P467Opt
import CriticalFK.P467Base

/-! P467, part 28: the chain of lengths inside a bead of the level `n ≥ 1`: given the lengths `p` of the bead its law is the bead kernel (`chain_ker`);
the canonical numbering of the lengths (`can_canon`). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P467
open S41 S44

/-- The chain of lengths inside a bead of the level `n`. -/
def YY (s : Side) (n : ℕ) (y : Duo) : Chain (ℝ × ℝ) := Chain.mk (chn s (lnsD (row (if n = 0 then s else s.opp) s.opp (y, nodeLine s n y.2))))
theorem measurable_YY (s : Side) (n : ℕ) : Measurable (YY s n) :=
  Chain.measurable_mk.comp ((measurable_chn s).comp (measurable_lnsD.comp ((measurable_row _ _).comp (measurable_id.prodMk ((measurable_node s n).comp measurable_snd)))))

theorem YY_phi {s : Side} {n : ℕ} {y : Duo} (h : NodeOK s n y) : YY s n y = phi s (Cut.side 2 (if n = 0 then s else s.opp) (y.1, nodeLine s n y.2)) := by
  unfold YY phi; rw [row_lns h.gc (h.side _)]

variable {Q B : ℝ × ℝ → Measure (Chain (ℝ × ℝ))}

/-- The chain and the disk of a bead, as an integral over the lengths. -/
theorem weld_bead (hQ : S42.IsChainKernel n1 n3 Q) (s : Side) {G : ℝ × ℝ → ℝ≥0∞} {f : Chain (ℝ × ℝ) → ℝ≥0∞} (mG : Measurable G) (mf : Measurable f) :
    weldInt (chainBy 2 1 s) (diskBy 2 2 s.opp) (fun r' r => G (ol s (plainBeads 2 r), (tl (phi s (plainBeads 2 r'))).2) * f (phi s (plainBeads 2 r'))) =
      ∫⁻ p in quadrant, G p * P452.R n1 Q f p := by
  have mP := measurable_Pf hQ mf
  have m0 : Measurable fun x : ℝ × Chain (Bead 2) => G (ol s x.2, x.1) := mG.comp (((measurable_ol s).comp measurable_snd).prodMk measurable_fst)
  obtain ⟨U, mU, hU⟩ := other (fam_disk s.opp s.opp) m0
  have s1 : weldInt (chainBy 2 1 s) (diskBy 2 2 s.opp) (fun r' r => G (ol s (plainBeads 2 r), (tl (phi s (plainBeads 2 r'))).2) * f (phi s (plainBeads 2 r'))) =
      ∫⁻ m in Ioi 0, ∫⁻ r', U (m, (tl (phi s (plainBeads 2 r'))).2) * f (phi s (plainBeads 2 r')) ∂chainBy 2 1 s m := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun m hm => lintegral_congr fun r' => ?_
    exact (lintegral_mul_const _ (m0.comp (measurable_prodMk_left.comp (measurable_plainBeads 2)))).trans
      (congrArg (· * f (phi s (plainBeads 2 r'))) (hU m hm (tl (phi s (plainBeads 2 r'))).2))
  have mH : Measurable fun x : ℝ × (ℝ × ℝ) => U (x.1, x.2.2) := mU.comp (measurable_fst.prodMk measurable_snd.snd)
  have s2 : ∀ p : ℝ × ℝ, n1 p.1 p.2 * (U (co s (pr s p), p.2) * ∫⁻ y, f y ∂Q p) = Pf Q f p * U (p.1, p.2) := fun p => by
    have : co s (pr s p) = p.1 := by cases s <;> rfl
    rw [this]; unfold Pf; ring
  rw [s1]
  refine (by_law hQ s s mH mf).trans ?_
  simp only [s2]
  rw [quad_fub (F := fun p => Pf Q f p * U (p.1, p.2)) (mP.mul (mU.comp (measurable_fst.prodMk measurable_snd))),
    quad_fub (F := fun p => G p * P452.R n1 Q f p) (P452.meas_GR measurable_n1 hQ.meas mG mf)]
  refine lintegral_congr fun t => ?_
  have mg : Measurable fun x : ℝ × ℝ => Pf Q f (x.1, t) * G (x.2, t) := (mP.comp (measurable_fst.prodMk measurable_const)).mul (mG.comp (measurable_snd.prodMk measurable_const))
  have a1 : ∫⁻ m in Ioi 0, Pf Q f (m, t) * U (m, t) = ∫⁻ m in Ioi 0, ∫⁻ r, Pf Q f (m, t) * G (ol s (plainBeads 2 r), t) ∂diskBy 2 2 s.opp m := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun m hm => ?_
    exact (congrArg (Pf Q f (m, t) * ·) (hU m hm t).symm).trans (lintegral_const_mul _ (m0.comp (measurable_prodMk_left.comp (measurable_plainBeads 2)))).symm
  have mW : Measurable fun x : ℝ × ℝ => ENNReal.ofReal ((x.2 + x.1) ^ (-2 : ℝ)) * (Pf Q f (x.1, t) * G (x.2, t)) :=
    (((measurable_snd.add measurable_fst).pow_const _).ennreal_ofReal).mul mg
  refine a1.trans ((disk_two s mg).trans ?_)
  refine (lintegral_lintegral_swap (μ := volume.restrict (Ioi (0 : ℝ))) (ν := volume.restrict (Ioi (0 : ℝ)))
    (f := fun m l => ENNReal.ofReal ((l + m) ^ (-2 : ℝ)) * (Pf Q f (m, t) * G (l, t))) mW.aemeasurable).trans ?_
  refine lintegral_congr fun l => ?_
  unfold P452.R
  have mR : Measurable fun m : ℝ => ENNReal.ofReal ((l + m) ^ (-2 : ℝ)) * Pf Q f (m, t) :=
    (((measurable_id.const_add l).pow_const _).ennreal_ofReal).mul (mP.comp (measurable_id.prodMk measurable_const))
  refine Eq.trans ?_ (lintegral_const_mul _ mR)
  exact lintegral_congr fun m => by
    show _ = G (l, t) * (ENNReal.ofReal ((l + m) ^ (-2 : ℝ)) * Pf Q f (m, t))
    ring

/-- **(C2) for the lengths.** -/
theorem second_law (c2 : CriticalFK.S41.C2) (hQ : S42.IsChainKernel n1 n3 Q) (s : Side) {n : ℕ} (hn : n ≠ 0) : ∃ c : ℝ≥0∞, 0 < c ∧ c < ⊤ ∧
    ∀ (G : ℝ × ℝ → ℝ≥0∞) (f : Chain (ℝ × ℝ) → ℝ≥0∞), Measurable G → Measurable f →
      ∫⁻ y, G (pr s (sideLens 2 y.1)) * f (YY s n y) ∂MB s n = c * ∫⁻ p in quadrant, G p * P452.R n1 Q f p := by
  have hl := force_left s
  have hr := force_right s
  have hS := (c2 false s.opp).1
  have eq3 : lineLaw false s.opp = adjLaw 4 (s.select 0 (-1)) (s.select (-1) 0) := by cases s <;> rfl
  unfold SecondCut at hS
  rw [eq3] at hS
  have hS' := cut_nrm hl hr ae_D3 hS
  rw [← line_law s hn] at hS'
  obtain ⟨hm, c, c0, c1, hc⟩ := hS'
  refine ⟨c, c0, c1, fun G f mG mf => ?_⟩
  let Ω : Chain (Bead 2) × Chain (Bead 2) → ℝ≥0∞ := fun q => G (ol s q.1, (tl (phi s q.2)).2) * f (phi s q.2)
  have mΩ : Measurable Ω := (mG.comp (((measurable_ol s).comp measurable_fst).prodMk (measurable_tl.comp ((measurable_phi s).comp measurable_snd)).snd)).mul
    (mf.comp ((measurable_phi s).comp measurable_snd))
  let Ω' : Chain (Bead 2) × Chain (Bead 2) → ℝ≥0∞ := fun q => Ω (s.select q.1 q.2, s.select q.2 q.1)
  have mΩ' : Measurable Ω' := mΩ.comp (by
    cases s
    · exact measurable_id
    · exact measurable_snd.prodMk measurable_fst)
  have e0 : ∀ q : Cut, Ω' (Cut.sides 2 q) = Ω (Cut.side 2 s q, Cut.side 2 s.opp q) := fun q => by cases s <;> rfl
  have e1 : ∫⁻ y, G (pr s (sideLens 2 y.1)) * f (YY s n y) ∂MB s n = ∫⁻ y, Ω' (Cut.sides 2 (y.1, nodeLine s n y.2)) ∂MB s n := by
    refine lintegral_congr_ae ((node_ok c2 s hn).mono fun y hy => ?_)
    have a1 := hy.tot.1 s
    have a2 := hy.tot.1 s.opp
    rw [row_lns hy.gc (hy.side s)] at a1
    rw [row_lns hy.gc (hy.side s.opp)] at a2
    have b : pr s (sideLens 2 y.1) = (ol s (Cut.side 2 s (y.1, nodeLine s n y.2)), (tl (phi s (Cut.side 2 s.opp (y.1, nodeLine s n y.2)))).2) := by
      refine Prod.ext ?_ ?_
      · show co s _ = (totL s _).toReal; rw [a1, co_sl]
      · show co s.opp _ = (S42.trunk (chn s _)).toReal; rw [trunk_chn, a2, co_sl]
    simp only
    rw [e0, YY_phi hy, ite_eq_right hn, b]
  have e2 : ∫⁻ y, Ω' (Cut.sides 2 (y.1, nodeLine s n y.2)) ∂MB s n = ∫⁻ q, Ω' (Cut.sides 2 q) ∂(D3.map nrm).prod ((beadData s n).law.map (nodeLine s n)) := by
    have e : (MB s n).map (Prod.map id (nodeLine s n)) = (D3.map nrm).prod ((beadData s n).law.map (nodeLine s n)) := by
      unfold MB; rw [← Measure.map_prod_map _ _ measurable_id (measurable_node s n), Measure.map_id]
    have hm' := mΩ'.comp_aemeasurable hm
    rw [← e] at hm' ⊢
    exact (lintegral_map' hm' (measurable_id.prodMap (measurable_node s n)).aemeasurable).symm
  rw [e1, e2, hc Ω' mΩ', ← weld_bead hQ s mG mf]
  congr 1
  cases s
  · exact weld_swap (fam_disk .right .right) (fam_chain .left .right) (F := fun q => Ω (plainBeads 2 q.1, plainBeads 2 q.2))
      (mΩ.comp (((measurable_plainBeads 2).comp measurable_fst).prodMk ((measurable_plainBeads 2).comp measurable_snd)))
  · rfl

/-- **The chain inside a bead given the lengths of the bead.** -/
theorem chain_ker (c2 : CriticalFK.S41.C2) {c : ℝ} (M : S42.Masses n1 n3 c) (hQ : S42.IsChainKernel n1 n3 Q) (hB : S42.IsBeadKernel n3 B) (s : Side) {n : ℕ} (hn : n ≠ 0)
    {f : Chain (ℝ × ℝ) → ℝ≥0∞} (mf : Measurable f) : ∀ᵐ p ∂rho 3, ∫⁻ y, f (YY s n y) ∂kd 3 (beadData s n) p = ∫⁻ y, f y ∂B (pr s p) := by
  obtain ⟨k, k0, k1, hk⟩ := second_law c2 hQ s hn
  have h3 : W23 3 := Or.inr rfl
  let X : (Chain (ℝ × ℝ) → ℝ≥0∞) → ℝ × ℝ → ℝ≥0∞ := fun f p => ∫⁻ y, f (YY s n y) ∂kd 3 (beadData s n) p
  have mX : ∀ {f : Chain (ℝ × ℝ) → ℝ≥0∞}, Measurable f → Measurable (X f) := fun mf =>
    (Measure.measurable_lintegral (mf.comp (measurable_YY s n))).comp (measurable_kd 3 (beadData s n))
  have key : ∀ {f : Chain (ℝ × ℝ) → ℝ≥0∞}, Measurable f → ∀ᵐ p ∂volume.restrict quadrant, ms 3 (pr s p) * X f (pr s p) = k * P452.R n1 Q f p := fun {f} mf => by
    refine P452.ae_of_tests (((measurable_ms 3).mul (mX mf)).comp (measurable_pr s)) ((P452.meas_R measurable_n1 hQ.meas mf).const_mul k) fun G mG => ?_
    have a := hk G f mG mf
    have mGp : Measurable fun p => G (pr s p) := mG.comp (measurable_pr s)
    have b : ∫⁻ y, G (pr s (sideLens 2 y.1)) * f (YY s n y) ∂MB s n = ∫⁻ p, G (pr s p) * X f p ∂rho 3 := by
      refine (int_kd h3 (F := fun y => G (pr s (sideLens 2 y.1)) * f (YY s n y)) ((mGp.comp (measurable_sl.comp measurable_fst)).mul (mf.comp (measurable_YY s n)))).trans
        (lintegral_congr_ae ((kd_sl (b := beadData s n) h3).mono fun p hp => ?_))
      exact (lintegral_congr_ae (hp.mono fun y hy => by simp only [hy])).trans (lintegral_const_mul _ (mf.comp (measurable_YY s n)))
    have d : ∫⁻ p, G (pr s p) * X f p ∂rho 3 = ∫⁻ p in quadrant, G p * (ms 3 (pr s p) * X f (pr s p)) := by
      refine (lintegral_withDensity_eq_lintegral_mul _ (measurable_ms 3) (mGp.mul (mX mf))).trans ?_
      refine (quad_int s ((measurable_ms 3).mul (mGp.mul (mX mf)))).symm.trans (lintegral_congr fun p => ?_)
      show ms 3 (pr s p) * (G (pr s (pr s p)) * X f (pr s p)) = _
      rw [pr_pr]; ring
    refine (d.symm.trans (b.symm.trans a)).trans ?_
    refine (lintegral_const_mul _ (P452.meas_GR measurable_n1 hQ.meas mG mf)).symm.trans (lintegral_congr fun p => ?_)
    ring
  obtain ⟨b, b0, b1, hb⟩ := P452.bead_ae M hQ hB
  have res : ∀ᵐ p ∂volume.restrict quadrant, X f (pr s p) = ∫⁻ y, f y ∂B p := by
    have m1 : Measurable fun _ : Chain (ℝ × ℝ) => (1 : ℝ≥0∞) := measurable_const
    filter_upwards [key mf, key m1, hb f mf, hb _ m1, P452.n3_pos M, P452.n3_fin M] with p h1 h2 h3 h4 h5 h6
    have x1 : X (fun _ => 1) (pr s p) = 1 := by simp [X]
    have x2 : ∫⁻ _, (1 : ℝ≥0∞) ∂B p = 1 := by have := hB.prob p; simp
    rw [x1, mul_one] at h2
    rw [x2, mul_one] at h4
    have r0 : P452.R n1 Q (fun _ => 1) p ≠ 0 := fun h => h5 (by rw [h4, h, mul_zero])
    have rt : P452.R n1 Q (fun _ => 1) p ≠ ⊤ := fun h => h6.ne (by rw [h4, h, ENNReal.mul_top b0.ne'])
    rw [P452.ratio h1 h2 (by rw [h2]; exact mul_ne_zero k0.ne' r0) (by rw [h2]; exact ENNReal.mul_ne_top k1.ne rt) k0.ne' k1.ne,
      P452.ratio h3 h4 h5 h6.ne b0.ne' b1.ne]
  exact ae_rho_of (((quad_pr s).quasiMeasurePreserving.ae res).mono fun p hp => by rwa [pr_pr] at hp)

/-! ## The numbering -/

theorem can_canon (s : Side) {r : RawChain HField} (h : plainBeads 2 r ∈ T0 s.opp) {k : ℕ} {p : ℝ × (ℝ × ℝ)} (hk : chn s (lns (can s.opp (plainBeads 2 r))) k = some p) :
    p.1 = S42.trunkBefore (chn s (lns (can s.opp (plainBeads 2 r)))) k ∧ ∀ j < k, ∃ q, chn s (lns (can s.opp (plainBeads 2 r))) j = some q ∧ p.2.2 < q.2.2 := by
  obtain ⟨a, b⟩ := (mem_T0 s.opp r).1 h
  have e : chn s (lns (can s.opp (plainBeads 2 r))) = (cl (len 2 s.opp) r).map fun h => pr s (sideLens 2 h) := by
    rw [can_plain _ a]
    funext k
    show (((cl (len 2 s.opp) r k).map _).map _).map _ = (cl (len 2 s.opp) r k).map _
    cases hk : cl (len 2 s.opp) r k with
    | none => rfl
    | some q => simp only [Option.map_some]; rw [sl_nrm (cl_mem a hk)]
  rw [e] at hk ⊢
  have nb := b.nb_cl
  have hc : ∀ {j : ℕ} {q : ℝ × HField}, cl (len 2 s.opp) r j = some q → ((cl (len 2 s.opp) r).map fun h => pr s (sideLens 2 h)) j = some (q.1, pr s (sideLens 2 q.2)) := fun {j q} hq => by
    show (cl (len 2 s.opp) r j).map _ = _; rw [hq]; rfl
  obtain ⟨q, hq, rfl⟩ : ∃ q, cl (len 2 s.opp) r k = some q ∧ (q.1, pr s (sideLens 2 q.2)) = p := by
    cases hq : cl (len 2 s.opp) r k with
    | none => simp [RawChain.map, hq] at hk
    | some q => exact ⟨q, rfl, Option.some_injective _ ((hc hq).symm.trans hk)⟩
  refine ⟨(nb k q hq).1.trans (congrArg ENNReal.toReal ?_), fun j hj => ?_⟩
  · unfold before S42.trunk
    refine tsum_congr fun j => ?_
    have l0 : lab ((cl (len 2 s.opp) r).map fun h => pr s (sideLens 2 h)) k = q.1 := P452.lab_some (hc hq)
    rw [l0]
    beta_reduce
    cases hj : cl (len 2 s.opp) r j with
    | none =>
      have : ((cl (len 2 s.opp) r).map fun h => pr s (sideLens 2 h)) j = none := by show (cl (len 2 s.opp) r j).map _ = _; rw [hj]; rfl
      rw [this]; simp
    | some u =>
      rw [P452.lab_some (hc hj), hc hj]
      simp only [Option.elim_some]
      split_ifs with hu
      · exact len_co (cl_mem a hj) s.opp
      · rfl
  · obtain ⟨u, hu, hlt⟩ := (nb k q hq).2 j hj
    refine ⟨_, hc hu, ?_⟩
    rw [len_co (cl_mem a hq), len_co (cl_mem a hu)] at hlt
    exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by show 0 ≤ co s.opp (sideLens 2 q.2); rw [co_sl]; exact ENNReal.toReal_nonneg)).1 hlt)

end CriticalFK.P467
