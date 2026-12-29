import CriticalFK.P1592Step

/-! P1592: `P1193.Gap5`: the limit law of the tree of one entry, by induction on the depth. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BoundedContinuousFunction
namespace CriticalFK.P1592
open I01 P564 P1193

/-- **A fresh entry**, at every depth. -/
theorem fresh_deep (hF : FreshLimit) (d : ℕ) {m : EntryMode} (e : EntryExtra) (hm : m.1 = true) {r : ℝ} (hr : 0 < r) :
    ∃ ν, IsLim d r m e ν := by
  obtain ⟨ν, hν, hl⟩ := hF m hm r hr
  obtain ⟨_, _, _⟩ := good_input
  obtain ⟨_, _, _⟩ := good_pair
  have cT : Continuous fun t : S12.PrimaryInput => (rootArea t, cutTree d t) := rootArea_continuous.prodMk (cutTree_continuous d)
  refine ⟨ν.map fun t => (rootArea t, cutTree d t), prob_map hν cT.measurable, fun P n m' h g => ?_⟩
  have mg : Measurable fun t : S12.PrimaryInput => g (rootArea t, cutTree d t) := g.continuous.measurable.comp cT.measurable
  rw [im cT.measurable g.continuous.measurable]
  have h1 : ∀ᶠ j in atTop, (m' j).1 = true := ((continuous_fst.tendsto m).comp h.mode).eventually ((isOpen_discrete {true}).mem_nhds hm)
  have h2 : ∀ᶠ j in atTop, (m' j).2.1 = m.2.1 :=
    (((continuous_fst.comp continuous_snd).tendsto m).comp h.mode).eventually ((isOpen_discrete {m.2.1}).mem_nhds rfl)
  have h3 : ∀ᶠ j in atTop, 0 < n j := by
    filter_upwards [h.size.eventually (lt_mem_nhds hr)] with j hj
    refine Nat.pos_of_ne_zero fun h0 => ?_
    rw [h0] at hj
    simp at hj
  refine (hl P n h.scale h.size (g.compContinuous ⟨_, cT⟩)).congr' ?_
  filter_upwards [h1, h2, h3] with j a b c
  rw [← law_fresh hm a b]
  have m1 : Measurable fun v : S08.Filling × Seeds => entryTree (P j) v.1 v.2 (m' j) :=
    (entryTree_measurable (P j)).comp (measurable_id.prodMk measurable_const)
  refine (im m1 mg).trans (Eq.trans (integral_congr_ae ?_) (im (readE_measurable d (P j) (m' j)) g.continuous.measurable).symm)
  filter_upwards [disk_size (n j)] with v hv
  change g (rootArea (entryTree (P j) v.1 v.2 (m' j)), _) = g (area (P j) v, _)
  rw [rootArea_fresh (P j) a (by rw [hv]; exact c) v.2]

/-- Depth 0: the area alone. -/
theorem zero_deep {m : EntryMode} (e : EntryExtra) {r : ℝ} (hr : 0 < r) : ∃ ν, IsLim 0 r m e ν := by
  obtain ⟨_, _, _⟩ := good_pair
  have cT : Continuous fun a : ℝ≥0∞ => ((a, S12.emptyPrimary) : Pair) := by fun_prop
  refine ⟨(discLaw r).map fun a => (a, S12.emptyPrimary), prob_map (discLaw_prob r) cT.measurable, fun P n m' h g => ?_⟩
  rw [im cT.measurable g.continuous.measurable]
  refine (area_limit h.scale hr h.size (g.compContinuous ⟨_, cT⟩)).congr fun j => ?_
  refine Eq.trans ?_ (im (readE_measurable 0 (P j) (m' j)) g.continuous.measurable).symm
  refine integral_congr_ae (.of_forall fun v => ?_)
  change g (area (P j) v, S12.emptyPrimary) = g (area (P j) v, cutTree 0 _)
  congr 2

theorem jump_eq {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    ∀ᵐ v ∂S07.cornerLaw (u, 1 - u), ∀ i, jump i v = S07.jumpSize v (S48.bySize v i) := by
  filter_upwards [P662.FanJumpSizes_of _ (corner_quadrant hu)] with v hv i
  have h : v ∈ P660.RankSet := by
    refine ⟨fun n m hn hm he => hv.1 hn hm he, fun N => ?_⟩
    obtain ⟨n, hn, hN⟩ := hv.2.exists_gt N
    exact ⟨n, hN.le, hn⟩
  unfold jump
  rw [P908.bySize_eq h]

/-- **The step**, for an inherited entry. -/
theorem step_deep (hB : FiniteBranch) (hL : RootLimit) (hS : SplitArea) {d : ℕ} (hd : Deep d) {m : EntryMode} {e : EntryExtra}
    (hm : Reg m e) (hb : m.1 = false) {r : ℝ} (hr : 0 < r) : ∃ ν, IsLim (d + 1) r m e ν := by
  obtain ⟨K, hKm, hK⟩ := kernel_of hd
  obtain ⟨u, hu, κ₀, hκ, hreg, hlim⟩ := hL m e hm hb
  let κ : ℕ → S07.CornerPath → EntryMode × EntryExtra := fun i => (hκ i).mk
  have hκe : ∀ᵐ v ∂S07.cornerLaw (u, 1 - u), ∀ i, κ₀ i v = κ i v := ae_all_iff.2 fun i => (hκ i).ae_eq_mk
  have hG : GoodLimit u κ := by
    refine ⟨hu, fun i => (hκ i).measurable_mk, jump_eq hu, ?_⟩
    filter_upwards [hκe, hreg, jump_eq hu] with v a b c i
    rw [c i, ← a i]; exact b i
  refine ⟨stepLaw d K r m hG, stepLaw_prob d K r m hG, fun P n m' h g => ?_⟩
  obtain ⟨_, _, _⟩ := good_slot
  refine P564.weak_of_cylinders (X := ℝ≥0∞) (E := Unit ⊕ S12.PrimaryNode) (ι := S12.Address)
    (μ := fun j => cutLaw (d + 1) (P j) (n j) (m' j)) (ν := stepLaw d K r m hG) (fun j => inferInstance) (stepLaw_prob d K r m hG)
    (fun I f => ?_) g
  refine tendsto_of_subseq_tendsto fun s hs => ?_
  have hn : Tendsto n atTop atTop := by
    refine tendsto_natCast_atTop_iff.1 ((h.size.pos_mul_atTop hr h.scale).congr' ?_)
    filter_upwards [h.scale.eventually_gt_atTop 0] with j hj; field_simp
  have hmode : ∀ᶠ j in atTop, (m' j).1 = false := ((continuous_fst.tendsto m).comp h.mode).eventually ((isOpen_discrete {false}).mem_nhds hb)
  obtain ⟨haim, ι, hι, Q, hQ, hw, hp, hae⟩ := hlim (fun j => n (s j)) (fun j => m' (s j)) (hn.comp hs) (h.mode.comp hs) ((h.extra hb).comp hs)
  obtain ⟨J, hJ⟩ := eventually_atTop.1 ((hι.tendsto_atTop.eventually haim).and
    ((hs.comp hι.tendsto_atTop).eventually ((hn.eventually_ge_atTop 2).and hmode)))
  have hsh : Tendsto (fun j => j + J) atTop atTop := tendsto_add_atTop_nat J
  have ht : Tendsto (fun j => s (ι (j + J))) atTop atTop := hs.comp (hι.tendsto_atTop.comp hsh)
  refine ⟨fun j => ι (j + J), ?_⟩
  have hbk : ∀ᵐ z ∂Q, ∀ i, κ₀ i z.2 = κ i z.2 := ae_of_ae_map measurable_snd.aemeasurable (by rw [hp]; exact hκe)
  have hjk : ∀ᵐ z ∂Q, ∀ i, jump i z.2 = S07.jumpSize z.2 (S48.bySize z.2 i) :=
    ae_of_ae_map measurable_snd.aemeasurable (by rw [hp]; exact jump_eq hu)
  have hco : Coupled u r m e κ (fun j => P (s (ι (j + J)))) (fun j => n (s (ι (j + J)))) (fun j => m' (s (ι (j + J)))) Q
      (fun j z => z.1 (j + J)) Prod.snd := by
    refine ⟨⟨h.scale.comp ht, h.size.comp ht, h.mode.comp ht, fun hb => (h.extra hb).comp ht⟩, fun j => ?_, hQ,
      fun j => (measurable_pi_apply _).comp measurable_fst, measurable_snd, fun j => hw (j + J), hp, ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨a, b, c⟩ := hJ (j + J) (Nat.le_add_left _ _)
      exact ⟨b, c, a⟩
    · filter_upwards [hae] with z hz ε hε using hsh.eventually (hz.1 ε hε)
    · filter_upwards [hae] with z hz i using hsh.eventually (hz.2 i).1
    · filter_upwards [hae, hjk] with z hz hz' i
      rw [hz' i]; exact (hz.2 i).2.1.comp hsh
    · filter_upwards [hae, hbk] with z hz hz' i
      rw [← hz' i]; exact (hz.2 i).2.2.1.comp hsh
    · filter_upwards [hae, hbk] with z hz hz' i
      rw [← hz' i]; exact (hz.2 i).2.2.2.comp hsh
  exact step_along hB hS hK hm hb hr hG hco I f

theorem deep (hF : FreshLimit) (hB : FiniteBranch) (hL : RootLimit) (hS : SplitArea) : ∀ d, Deep d := by
  intro d
  induction d with
  | zero => exact fun m e _ r hr => zero_deep e hr
  | succ d ih =>
    intro m e hm r hr
    cases hb : m.1 with
    | true => exact fresh_deep hF (d + 1) e hb hr
    | false => exact step_deep hB hL hS ih hm hb hr

theorem Gap5_of : CriticalFK.P1193.Gap5 := fun hF hB hL hS d => claim_of (deep hF hB hL hS d)

end CriticalFK.P1592
#print axioms CriticalFK.P1592.Gap5_of
