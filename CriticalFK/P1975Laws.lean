import CriticalFK.P1975Start
import CriticalFK.P1975Pair
import CriticalFK.P1944Laws
import CriticalFK.P1940Seed

/-! P1975: **`Nodes` holds for almost every seed**: the null sets of one disk go to all addresses (`P1854.ChainAt`) and to the rays of all births. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1975
open P1854 S07
open S44 (levelLaw)
open P1943 (height twoLaw)

/-! ### Laws of the marks -/

/-- Source and two targets of one list are independent uniform numbers. -/
theorem three_law {i j : ℕ} (hij : i ≠ j) : MeasurePreserving (fun m : Mark => (m 0,(m (i+1),m (j+1)))) markLaw (P475.un.prod (P475.un.prod P475.un)) := by
  have e : unif = P475.un := P1943.unif_eq
  rw [← e]
  have hi : iIndepFun (fun (i : ℕ) (v : ℕ → ℝ) => v i) markLaw := iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id
  have ev : ∀ k, markLaw.map (fun v : Mark => v k) = unif := fun k => Measure.infinitePi_map_eval _ k
  have m : ∀ k, Measurable fun v : Mark => v k := measurable_pi_apply
  have h1 := (indepFun_iff_map_prod_eq_prod_map_map (m (i+1)).aemeasurable (m (j+1)).aemeasurable).1 (hi.indepFun (by omega : i+1 ≠ j+1))
  have h2 := (hi.indepFun_prodMk m (i+1) (j+1) 0 (by omega) (by omega)).symm
  have h3 := (indepFun_iff_map_prod_eq_prod_map_map (m 0).aemeasurable ((m (i+1)).prodMk (m (j+1))).aemeasurable).1 h2
  rw [h1, ev, ev, ev] at h3
  exact ⟨(m 0).prodMk ((m (i+1)).prodMk (m (j+1))), h3⟩

/-- The disk rooted at a uniform source, its field, and two targets. -/
theorem birth_law {i j : ℕ} (hij : i ≠ j) : MeasurePreserving
    (fun x : Germ × Mark => (((birthDisk x.1.1 (x.2 0),x.1.2),(x.2 (i+1),x.2 (j+1))) : (S05.D × Fld dWin) × (ℝ × ℝ))) (germLaw.prod markLaw) twoLaw := by
  have p0 := (MeasurePreserving.id germLaw).prod (three_law hij)
  have p1 := (measurePreserving_prodAssoc germLaw P475.un (P475.un.prod P475.un)).symm.comp p0
  have sk : MeasurePreserving (fun q : ℝ × S05.D => (q.1,birthDisk q.2 q.1)) (P475.un.prod (S05.K 2 1)) (P475.un.prod (S05.K 2 1)) :=
    (MeasurePreserving.id _).skew_product (g := fun u d => birthDisk d u) (P1940.birthDisk_meas.comp measurable_swap)
      (Eventually.of_forall fun u => P468.sampled_shift one_pos (P149.critical_boundary_good one_pos) u)
  have s1 := (measurePreserving_snd (μ := P475.un) (ν := S05.K 2 1)).comp sk
  have s2 := (s1.prod (MeasurePreserving.id (levelLaw 0))).comp
    ((measurePreserving_prodAssoc P475.un (S05.K 2 1) (levelLaw 0)).symm.comp (Measure.measurePreserving_swap (μ := germLaw) (ν := P475.un)))
  exact (s2.prod (MeasurePreserving.id (P475.un.prod P475.un))).comp p1

/-- The order of the variables in the samples of P650. -/
theorem two_inp : MeasurePreserving (fun x : (S05.D × Fld dWin) × (ℝ × ℝ) => (((x.1.1,(x.2.1,x.1.2)),x.2.2) : P650.Inp × ℝ)) twoLaw
    (P650.inpLaw.prod P475.un) := by
  have a1 := (measurePreserving_prodAssoc ((S05.K 2 1).prod (levelLaw 0)) P475.un P475.un).symm
  have a2 := measurePreserving_prodAssoc (S05.K 2 1) (levelLaw 0) P475.un
  have a3 := (MeasurePreserving.id (S05.K 2 1)).prod (Measure.measurePreserving_swap (μ := levelLaw 0) (ν := P475.un))
  exact ((a3.comp a2).prod (MeasurePreserving.id P475.un)).comp a1

/-- Spare variables do not matter. -/
theorem drop_ext {P : P650.Inp → ℝ → Prop} (h : ∀ᵐ x ∂P650.law.prod unif, P x.1.1 x.2) : ∀ᵐ x ∂P650.inpLaw.prod P475.un, P x.1 x.2 := by
  rw [P1943.unif_eq] at h
  have a1 := measurePreserving_prodAssoc P650.inpLaw P475.un P650.extLaw
  have a2 := (MeasurePreserving.id P650.inpLaw).prod (Measure.measurePreserving_swap (μ := P475.un) (ν := P650.extLaw))
  have a3 := (measurePreserving_prodAssoc P650.inpLaw P650.extLaw P475.un).symm
  have h' : ∀ᵐ x ∂(P650.inpLaw.prod P475.un).prod P650.extLaw, P x.1.1 x.1.2 := (a3.comp (a2.comp a1)).quasiMeasurePreserving.ae h
  filter_upwards [Measure.ae_ae_of_ae_prod h'] with x hx
  obtain ⟨e, he⟩ := hx.exists
  exact he

/-- All rays of one birth. -/
theorem rays_ae (hS : ∀ᵐ w ∂P650.law, Cutting w.1.1 w.1.2.2 w.1.2.1) (hA : ∀ᵐ x ∂P650.law.prod unif, Agree x.1.1.1 x.1.1.2.2 x.1.1.2.1 x.2) :
    ∀ᵐ x ∂germLaw.prod markLaw, RaysOK x.1.1 x.1.2 x.2 := by
  have h := drop_ext (P := fun v p => Cutting v.1 v.2.2 v.2.1 ∧ Agree v.1 v.2.2 v.2.1 p) ((Measure.quasiMeasurePreserving_fst.ae hS).and hA)
  have h' := two_inp.quasiMeasurePreserving.ae h
  have k : ∀ i j, ∀ᵐ x ∂germLaw.prod markLaw, i ≠ j → Cutting (birthDisk x.1.1 (x.2 0)) x.1.2 (x.2 (i+1)) ∧
      Agree (birthDisk x.1.1 (x.2 0)) x.1.2 (x.2 (i+1)) (x.2 (j+1)) := fun i j => by
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => absurd hij h
    · exact ((birth_law hij).quasiMeasurePreserving.ae h').mono fun x hx _ => hx
  filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 (k i)] with x hx
  exact ⟨fun j => (hx j (j+1) (by omega)).1, fun i j hij => (hx i j hij).2⟩

/-! ### All addresses -/

theorem nodes_ae (h1 : S44.P5_3) (h2 : S44.TourUnique) (h3 : S44.Q13_fresh) (h4 : S44.Q17_return) (h5 : S44.Q17_clock) (h6 : S44.CritMap_exists)
    (h7 : S44.Q13_dense) (h8 : S44.R_coupling) (h9 : S44.R_marked) (h10 : S44.P5_3_mixed) (h11 : S44.Q13_grid) (h12 : S09.LabelInput_critical)
    (h13 : S44.Q16_source) (hJ : S44.R_jumpNodes) (hF : S44.Q13_fork) (hL : S44.R_lists) (ht : S44.Q13_target)
    (hC : ∀ a, ChainAt a) : ∀ᵐ ζ ∂seedLaw, Nodes ζ := by
  have hS := start_ae h1 h2 h3 h4 h5 h6 h10 h12 h13 hJ
  have hA := agree_ae h1 h2 h3 h4 h5 h6 h10 h12 h13 hJ hF hL ht
  have a1 : ∀ᵐ ζ ∂seedLaw, ∀ a, P1943.AtAddress 1 ζ a := ae_all_iff.2 fun a => by
    have h := P1943.address_ae (P1943.step_ae h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13) (P1943.ray_ae h1 h2 h3 h4 h5 h10 hJ)
      (P1943.fork_ae h1 h2 h3 h4 h5 h6 h10 h12 h13 hJ hF hL) (hC a) (m := Measure.dirac (1:ℝ))
    rw [Measure.dirac_prod] at h
    exact ae_of_ae_map measurable_prodMk_left.aemeasurable h
  have rk : ∀ᵐ w ∂P650.law, P650.path w ∈ P660.RankSet := by
    obtain ⟨hp, hl⟩ := P1943.path_law h1 h2 h3 h4 h5
    have k := P660.rankSet_ae
    rw [← hl] at k
    exact ae_of_ae_map hp k
  have a2 : ∀ᵐ ζ ∂seedLaw, ∀ a, P650.path (smp ζ.1 ζ.2 a) ∈ P660.RankSet := ae_all_iff.2 fun a =>
    ae_of_ae_map (hC a).sample.1 ((hC a).sample.2.ae_le (Measure.quasiMeasurePreserving_fst.ae rk))
  have mt : ∀ᵐ x ∂P650.law.prod unif, Met x.1 x.2 := by
    have ne : ∀ᵐ x ∂P650.law.prod unif, x.1.1.2.1 ≠ x.2 := by
      have := P1943.twoLaw_pres.quasiMeasurePreserving
      rw [← P1943.unif_eq] at this
      exact this.ae (Measure.quasiMeasurePreserving_snd.ae (P1943.targets_ae.mono fun _ h => h.2))
    filter_upwards [forkIn_ae h1 h2 h3 h4 h5 h6 h10 h12 h13 hJ hF hL, Measure.quasiMeasurePreserving_snd.ae P1943.unit_ae, ne,
      Measure.quasiMeasurePreserving_fst.ae hS, strict_ae h1 h2 h3 h4 h5] with x a b c d e
    exact met_of a b c d e
  have a3 : ∀ᵐ ζ ∂seedLaw, ∀ a j, ((gift ζ.1 ζ.2 a).Left ζ.2.1 j ∧ j ≠ (gift ζ.1 ζ.2 a).first ζ.2.1) →
      Met (smp ζ.1 ζ.2 a) ((gift ζ.1 ζ.2 a).place ζ.2.1 j) := ae_all_iff.2 fun a => ae_all_iff.2 fun j => by
    have b1 : AEMeasurable (fun ζ : P1854.Seed => ((smp ζ.1 ζ.2 a,(gift ζ.1 ζ.2 a).place ζ.2.1 j),(gift ζ.1 ζ.2 a).size))
        (seedLaw.restrict {ζ | (gift ζ.1 ζ.2 a).Left ζ.2.1 j ∧ j ≠ (gift ζ.1 ζ.2 a).first ζ.2.1}) :=
      (((hC a).sample.1.fst.prodMk (P1943.place_aemeasurable (hC a) j)).prodMk (hC a).sample.1.snd).restrict
    exact ae_imp_of_ae_restrict (ae_of_ae_map b1 (((hC a).next j).ae_le (Measure.quasiMeasurePreserving_fst.ae mt)))
  have a4 : ∀ᵐ ζ ∂seedLaw, (∀ a j, ζ.2.1 a j ∈ Ioo (0 : ℝ) 1) ∧ (∀ a, Function.Injective (ζ.2.1 a)) ∧
      ∀ a u v, 0 ≤ u → u < v → v ≤ 1 → ∃ n, ζ.2.1 a (n + 1) ∈ Ioo u v :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae P1943.marks_ae)
  have a5 := P1944.shown_ae hC (R := RaysOK) (rays_ae hS hA)
  filter_upwards [a1, a2, a3, a4, a5] with ζ b1 b2 b3 b4 b5
  have hs : ∀ a, 0 < (gift ζ.1 ζ.2 a).size := P1943.size_pos fun a => (b1 a).step
  refine ⟨fun a => (b1 a).step, b2, fun a j hj => ?_, fun a j hj hn => (b1 a).fork j hj hn, fun a j hj hn => b3 a j ⟨hj,hn⟩, b4.1, b4.2.2, b5⟩
  have := (b1 a).ray j hj (by rw [one_mul]; exact hs a)
  rwa [one_mul] at this

end CriticalFK.P1975
