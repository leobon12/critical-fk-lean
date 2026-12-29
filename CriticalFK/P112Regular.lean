import CriticalFK.P112Limit

/-! P112: the late times with one boundary value have a limit access. -/
noncomputable section
open Set Filter Topology IGBlueprint
open Lib.N78_Dec
open scoped ENNReal NNReal
namespace CriticalFK.P112
open CriticalFK.S05

variable {U T : Set ℂ} {F : ℂ → ℂ} {x₁ x₂ : ℝ} {γ : ℝ≥0 → ℂ} {σ : ℝ≥0}

theorem clos_comp {O S : Set ℂ} (hO : IsOpen O) {t z : ℂ} (hS : S ⊆ connectedComponentIn O t)
    (hz : z ∈ closure S) (hzO : z ∈ O) : z ∈ connectedComponentIn O t := by
  obtain ⟨x, hx, hxS⟩ := mem_closure_iff.1 hz _ hO.connectedComponentIn (mem_connectedComponentIn hzO)
  rw [connectedComponentIn_eq (hS hxS), ← connectedComponentIn_eq hx]
  exact mem_connectedComponentIn hzO

/-- **The late values do not come near both accesses from one arc.** -/
theorem no_two (c : Cut γ σ U T) (w : Two U F x₁ x₂ (γ σ)) {m : ℝ≥0} (hm : m < σ)
    (hr : γ σ ∈ pas γ m) (hl : ∀ τ ∈ Ioo m σ, γ τ ≠ γ σ)
    (a1 : ∀ m < σ, ∀ ε > 0, ∃ s ∈ Ioo m σ, ∃ y ∈ Ioo x₁ x₂, y < x₁ + ε ∧ F (cis y) = γ s)
    (a2 : ∀ m < σ, ∀ ε > 0, ∃ s ∈ Ioo m σ, ∃ y ∈ Ioo x₁ x₂, x₂ - ε < y ∧ F (cis y) = γ s) : False := by
  obtain ⟨t, ht⟩ := comp_ne c.hT
  obtain ⟨y0, hy0⟩ := exists_between w.h21
  have hb : ((1 / 2 : ℝ) : ℂ) * cis y0 ∈ sector x₂ (x₁ + 2 * Real.pi) :=
    ⟨(1 / 2, y0), ⟨by norm_num, hy0⟩, rfl⟩
  have h1 := no_sep c w hm hl a1 a2 ht hb
  have hO : IsOpen (loop F x₁ x₂)ᶜ := w.cpt.isClosed.isOpen_compl
  obtain ⟨s, hs⟩ := exists_between hm
  obtain ⟨V, hV, hUV, hTV⟩ := c.early s hs.2
  obtain ⟨τ, hτ, hτV, hτT⟩ := c.touch hs.2 hV hUV hTV
  have hτσ : τ ∈ Ioo m σ := ⟨hs.1.trans hτ.1, lt_of_le_of_ne hτ.2 fun k =>
    off_pas hV hτV (k ▸ pas_mono hs.1.le hr)⟩
  have hK : γ '' Ioo m σ ⊆ (loop F x₁ x₂)ᶜ := by
    refine w.off_loop (disjoint_left.2 ?_) ?_
    · rintro _ ⟨x, hx, rfl⟩ h; exact off_pas c.hU h (pas_mem hx.2.le)
    · rintro ⟨x, hx, h⟩; exact hl x hx h
  have hTC : T ⊆ connectedComponentIn (loop F x₁ x₂)ᶜ t :=
    (comp_conn c.hT).subset_connectedComponentIn ht
      (w.off_loop c.disj.symm fun k => off_pas c.hT k (pas_mem le_rfl))
  have h2 := clos_comp hO hTC hτT (hK ⟨τ, hτσ, rfl⟩)
  have h3 : γ '' Ioo m σ ⊆ connectedComponentIn (loop F x₁ x₂)ᶜ t := by
    rw [connectedComponentIn_eq h2]
    exact (isPreconnected_Ioo.image _ c.cont.continuousOn).subset_connectedComponentIn ⟨τ, hτσ, rfl⟩ hK
  obtain ⟨s1, hs1, y1, hy1, -, e⟩ := a1 m hm 1 one_pos
  obtain ⟨z, hz, hzC⟩ := w.h.near hy1 hO.connectedComponentIn (e ▸ h3 ⟨s1, hs1, rfl⟩)
  exact w.sides isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) hz hb hzC h1

/-- Late boundary values come near the access `p`. -/
def Acc (F : ℂ → ℂ) (γ : ℝ≥0 → ℂ) (σ : ℝ≥0) (p : ℂ) : Prop :=
  ∀ m < σ, ∀ O : Set ℂ, IsOpen O → p ∈ O → ∃ s ∈ Ioo m σ, ∃ q ∈ O, ‖q‖ = 1 ∧ F q = γ s

theorem acc_left {a b : ℝ} (hab : b < a + 2 * Real.pi) {m : ℝ≥0}
    (hall : ∀ s ∈ Ioo m σ, ∀ q, ‖q‖ = 1 → F q = γ s → ∃ y ∈ Ioo a b, cis y = q)
    (h : Acc F γ σ (cis a)) (hm : m < σ) :
    ∀ m < σ, ∀ ε > 0, ∃ s ∈ Ioo m σ, ∃ y ∈ Ioo a b, y < a + ε ∧ F (cis y) = γ s := by
  intro m' hm' ε hε
  obtain ⟨s, hs, q, hq, hq1, e⟩ := h (max m m') (max_lt hm hm') (cis '' Icc (a + ε) b)ᶜ
    (isCompact_Icc.image continuous_cis).isClosed.isOpen_compl (by
      rintro ⟨y, hy, k⟩
      exact cis_ne (show a < y by linarith [hy.1]) (by linarith [hy.2]) k.symm)
  obtain ⟨y, hy, rfl⟩ := hall s ⟨(le_max_left _ _).trans_lt hs.1, hs.2⟩ q hq1 e
  refine ⟨s, ⟨(le_max_right _ _).trans_lt hs.1, hs.2⟩, y, hy, ?_, e⟩
  by_contra k
  exact hq ⟨y, ⟨not_lt.1 k, hy.2.le⟩, rfl⟩

theorem acc_right {a b : ℝ} (hab : b < a + 2 * Real.pi) {m : ℝ≥0}
    (hall : ∀ s ∈ Ioo m σ, ∀ q, ‖q‖ = 1 → F q = γ s → ∃ y ∈ Ioo a b, cis y = q)
    (h : Acc F γ σ (cis b)) (hm : m < σ) :
    ∀ m < σ, ∀ ε > 0, ∃ s ∈ Ioo m σ, ∃ y ∈ Ioo a b, b - ε < y ∧ F (cis y) = γ s := by
  intro m' hm' ε hε
  obtain ⟨s, hs, q, hq, hq1, e⟩ := h (max m m') (max_lt hm hm') (cis '' Icc a (b - ε))ᶜ
    (isCompact_Icc.image continuous_cis).isClosed.isOpen_compl (by
      rintro ⟨y, hy, k⟩
      exact cis_ne (show y < b by linarith [hy.2]) (by linarith [hy.1]) k)
  obtain ⟨y, hy, rfl⟩ := hall s ⟨(le_max_left _ _).trans_lt hs.1, hs.2⟩ q hq1 e
  refine ⟨s, ⟨(le_max_right _ _).trans_lt hs.1, hs.2⟩, y, hy, ?_, e⟩
  by_contra k
  exact hq ⟨y, ⟨hy.1.le, not_lt.1 k⟩, rfl⟩

theorem angle {q : ℂ} (hq : ‖q‖ = 1) (x : ℝ) : ∃ y ∈ Ico x (x + 2 * Real.pi), cis y = q := by
  obtain ⟨z, rfl⟩ := Lib.N49_3Fin.exists_cis hq
  refine ⟨_, toIcoMod_mem_Ico Real.two_pi_pos x z, ?_⟩
  have h2 : toIcoMod Real.two_pi_pos x z = z + ((-toIcoDiv Real.two_pi_pos x z : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [toIcoMod, zsmul_eq_mul]; push_cast; ring
  rw [h2, cis_shift]

/-- **One limit access.** -/
theorem acc_unique (c : Cut γ σ U T) (h : Cht U F) {p q : ℂ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (ep : F p = γ σ) (eq : F q = γ σ) (h1 : Acc F γ σ p) (h2 : Acc F γ σ q) : p = q := by
  by_contra hne
  obtain ⟨x, y, hxy, hyx, rfl, rfl⟩ := exists_two hp hq hne
  have w : Two U F x y (γ σ) := ⟨h, hxy, hyx, ep, eq⟩
  obtain ⟨m, -, hm, hr, hl⟩ := c.last c.pos
  have hang : ∀ s ∈ Ioo m σ, ∀ q, ‖q‖ = 1 → F q = γ s →
      (∃ z ∈ Ioo x y, cis z = q) ∨ ∃ z ∈ Ioo y (x + 2 * Real.pi), cis z = q := by
    intro s hs q hq e
    obtain ⟨z, hz, rfl⟩ := angle hq x
    have n1 : z ≠ x := fun k => hl s hs (by rw [← e, k, ep])
    have n2 : z ≠ y := fun k => hl s hs (by rw [← e, k, eq])
    rcases n2.lt_or_gt with k | k
    · exact Or.inl ⟨z, ⟨lt_of_le_of_ne hz.1 n1.symm, k⟩, rfl⟩
    · exact Or.inr ⟨z, ⟨k, hz.2⟩, rfl⟩
  by_cases hB : ∃ s ∈ Ioo m σ, ∃ z ∈ Ioo y (x + 2 * Real.pi), F (cis z) = γ s
  · obtain ⟨s, hs, z, hz, e⟩ := hB
    have hall : ∀ s ∈ Ioo m σ, ∀ q, ‖q‖ = 1 → F q = γ s → ∃ z ∈ Ioo y (x + 2 * Real.pi), cis z = q := by
      intro s' hs' q hq e'
      refine (hang s' hs' q hq e').resolve_left ?_
      rintro ⟨z', hz', rfl⟩
      refine h.two hxy hyx ep eq (K := γ '' Ioo m σ) (isPreconnected_Ioo.image γ c.cont.continuousOn) ?_ ?_ hz' hz
        ⟨s', hs', e'.symm⟩ ⟨s, hs, e.symm⟩
      · rintro ⟨x, hx, h⟩; exact hl x hx h
      · refine disjoint_left.2 ?_
        rintro _ ⟨x, hx, rfl⟩ h; exact off_pas c.hU h (pas_mem hx.2.le)
    exact no_two c w.swap hm hr hl (acc_left (by linarith) hall h2 hm)
      (acc_right (by linarith) hall (by rw [cis_add_turn]; exact h1) hm)
  · have hall : ∀ s ∈ Ioo m σ, ∀ q, ‖q‖ = 1 → F q = γ s → ∃ z ∈ Ioo x y, cis z = q := by
      intro s hs q hq e
      refine (hang s hs q hq e).resolve_right ?_
      rintro ⟨z, hz, rfl⟩
      exact hB ⟨s, hs, z, hz, e⟩
    exact no_two c w hm hr hl (acc_left hyx hall h1 hm) (acc_right hyx hall h2 hm)

/-- **There are late times with one boundary value.** -/
theorem regular (c : Cut γ σ U T) (h : Cht U F) {s : ℝ≥0} (hs : s < σ) :
    ∃ τ ∈ Ioo s σ, γ τ ≠ γ σ ∧ ∃! q, ‖q‖ = 1 ∧ F q = γ τ := by
  obtain ⟨m, hsm, hm, hr, hl⟩ := c.last hs
  by_contra hno
  push Not at hno
  obtain ⟨V, hV, hUV, hTV⟩ := c.early m hm
  obtain ⟨t, ht⟩ := comp_ne c.hT
  obtain ⟨u, hu⟩ := comp_ne c.hU
  have htU : t ∈ (closure U)ᶜ := disjoint_left.1 c.disjT ht
  set W := connectedComponentIn (closure U)ᶜ t with hW
  have hWo : IsOpen W := isClosed_closure.isOpen_compl.connectedComponentIn
  have hWU : Disjoint W U := disjoint_left.2 fun z hz hz' =>
    connectedComponentIn_subset _ _ hz (subset_closure hz')
  have hWU' : Disjoint (closure W) U := hWU.closure_left c.openU
  refine frontier_uncountable (comp_open (trk_compact c.cont m).isClosed hV) (comp_conn hV) hWo
    ⟨t, hTV ht, mem_connectedComponentIn htU⟩
    (fun k => disjoint_left.1 hWU' (k (hUV hu)) hu) ?_
  have hEoff : ∀ z ∈ frontier W ∩ V, z ∉ U ∧ z ∉ W ∧ ∃ τ ∈ Ioo m σ, γ τ = z := by
    rintro z ⟨hz, hzV⟩
    have h1 : z ∉ U := fun k => disjoint_left.1 hWU' (frontier_subset_closure hz) k
    have h2 : z ∈ closure U :=
      QuantumZipper.CA.Topo.frontier_connectedComponentIn_compl_subset isClosed_closure t hz
    have h3 : z ∈ pas γ σ := frontier_rim (trk_compact c.cont σ) c.hU
      (by rw [c.openU.frontier_eq]; exact ⟨h2, h1⟩)
    have h4 := off_pas hV hzV
    rw [pas_split hm.le] at h3
    obtain ⟨τ, hτ, rfl⟩ := h3.resolve_left h4
    refine ⟨h1, fun k => ?_, τ, ⟨lt_of_le_of_ne hτ.1 fun k => h4 (k ▸ pas_mem le_rfl),
      lt_of_le_of_ne hτ.2 fun k => h4 (k ▸ hr)⟩, rfl⟩
    rw [hWo.frontier_eq] at hz
    exact hz.2 k
  refine countable_arcs (F := F) fun z hz => ?_
  obtain ⟨hzU, hzW, τ, hτ, e⟩ := hEoff z hz
  have hzcU : z ∈ closure U :=
    QuantumZipper.CA.Topo.frontier_connectedComponentIn_compl_subset isClosed_closure t hz.1
  obtain ⟨q, hq, eq⟩ := h.lift hzcU hzU
  have h5 := hno τ ⟨hsm.trans_lt hτ.1, hτ.2⟩ (hl τ hτ)
  rw [e] at h5
  obtain ⟨q', ⟨hq', eq'⟩, hne⟩ : ∃ q', (‖q'‖ = 1 ∧ F q' = z) ∧ q' ≠ q := by
    by_contra k
    push Not at k
    exact h5 ⟨q, ⟨hq, eq⟩, fun y hy => k y hy⟩
  obtain ⟨x, y, hxy, hyx, rfl, rfl⟩ := exists_two hq' hq hne
  have w : Two U F x y z := ⟨h, hxy, hyx, eq', eq⟩
  have hO : IsOpen (loop F x y)ᶜ := w.cpt.isClosed.isOpen_compl
  have hWC : W ⊆ connectedComponentIn (loop F x y)ᶜ t :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn htU)
      (w.off_loop hWU hzW)
  have arc : ∀ a b : ℝ, (∀ v ∈ sector a b, F v ∉ connectedComponentIn (loop F x y)ᶜ t) →
      ∀ y' ∈ Ioo a b, F (cis y') ∈ frontier W ∩ V → F (cis y') = z := by
    intro a b hab y' hy' hE
    by_contra k
    have h6 : F (cis y') ∈ (loop F x y)ᶜ := fun h7 => (w.sub h7).elim k (hEoff _ hE).1
    obtain ⟨v, hv, hv'⟩ := h.near hy' hO.connectedComponentIn
      (clos_comp hO hWC (frontier_subset_closure hE.1) h6)
    exact hab v hv hv'
  by_cases hA : ∃ v ∈ sector x y, F v ∈ connectedComponentIn (loop F x y)ᶜ t
  · obtain ⟨v, hv, hv'⟩ := hA
    exact ⟨y, x + 2 * Real.pi, hyx, eq, arc _ _ fun v' hv1 hv2 =>
      w.sides isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) hv hv1 hv' hv2⟩
  · push Not at hA
    exact ⟨x, y, hxy, eq', arc _ _ hA⟩

/-- The selected angle is an angle of the value. -/
theorem prime_spec (h : Cht U F) {z : ℂ} (hz : ∃ q, ‖q‖ = 1 ∧ F q = z) :
    ‖primePreimage F z‖ = 1 ∧ F (primePreimage F z) = z := by
  have hc : Continuous fun a : ℝ => S04.circleFrom 1 a := by unfold S04.circleFrom; fun_prop
  have hn : ∀ a : ℝ, ‖S04.circleFrom 1 a‖ = 1 := fun a => by
    rw [S04.circleFrom, one_mul]; exact Complex.norm_exp_ofReal_mul_I _
  set A : Set ℝ := {a : ℝ | a ∈ Icc 0 1 ∧ F (S04.circleFrom 1 a) = z} with hA
  have hcl : IsClosed A := isClosed_Icc.inter (isClosed_singleton.preimage
    (h.cont.comp_continuous hc fun a => by simp [hn]))
  have hne : A.Nonempty := by
    obtain ⟨q, hq, e⟩ := hz
    obtain ⟨y, hy, rfl⟩ := angle hq 0
    have hpi := Real.two_pi_pos
    refine ⟨y / (2 * Real.pi), ⟨div_nonneg hy.1 hpi.le, (div_le_one hpi).2 (by linarith [hy.2])⟩, ?_⟩
    rw [S04.circleFrom, one_mul, mul_div_cancel₀ _ hpi.ne']
    exact e
  have := hcl.csInf_mem hne ⟨0, fun a ha => ha.1.1⟩
  exact ⟨hn _, this.2⟩

/-- **The incoming access of a cut.** -/
theorem pinch (c : Cut γ σ U T) (h : Cht U F) {I : Set ℝ≥0}
    (hI : ∀ s, s ∈ I ↔ s < σ ∧ γ s ≠ γ σ ∧ ∃! q, ‖q‖ = 1 ∧ F q = γ s) :
    (𝓝[I] σ).NeBot ∧ ∃ p, ‖p‖ = 1 ∧ F p = γ σ ∧
      Tendsto (fun s => primePreimage F (γ s)) (𝓝[I] σ) (𝓝 p) := by
  have hne : (𝓝[I] σ).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, mem_closure_iff_nhds]
    intro N hN
    obtain ⟨l, hl, hlN⟩ := exists_Ioc_subset_of_mem_nhds hN ⟨0, c.pos⟩
    obtain ⟨τ, hτ, k1, k2⟩ := regular c h hl
    exact ⟨τ, hlN ⟨hτ.1, hτ.2.le⟩, (hI τ).2 ⟨hτ.2, k1, k2⟩⟩
  have hsp : ∀ s ∈ I, ‖primePreimage F (γ s)‖ = 1 ∧ F (primePreimage F (γ s)) = γ s := fun s hs =>
    prime_spec h ((hI s).1 hs).2.2.exists
  have hcirc : ∀ᶠ s in 𝓝[I] σ, primePreimage F (γ s) ∈ Metric.sphere (0 : ℂ) 1 := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact mem_sphere_zero_iff_norm.2 (hsp s hs).1
  have hacc : ∀ p, MapClusterPt p (𝓝[I] σ) (fun s => primePreimage F (γ s)) → ∀ m < σ, ∀ O : Set ℂ,
      IsOpen O → p ∈ O → ∃ s ∈ Ioo m σ, s ∈ I ∧ primePreimage F (γ s) ∈ O := by
    intro p hp m hm O hO hpO
    have h1 := (mapClusterPt_iff_frequently.1 hp O (hO.mem_nhds hpO)).and_eventually
      ((eventually_mem_nhdsWithin (a := σ) (s := I)).and
        (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds hm)))
    obtain ⟨s, h2, h3, h4⟩ := h1.exists
    exact ⟨s, ⟨h4, ((hI s).1 h3).1⟩, h3, h2⟩
  have hval : ∀ p ∈ Metric.sphere (0 : ℂ) 1, MapClusterPt p (𝓝[I] σ) (fun s => primePreimage F (γ s)) →
      F p = γ σ ∧ Acc F γ σ p := by
    intro p hp hcl
    refine ⟨?_, fun m hm O hO hpO => ?_⟩
    · by_contra hneq
      obtain ⟨O1, O2, ho1, ho2, h1, h2, hdis⟩ := t2_separation hneq
      obtain ⟨O3, ho3, h3, h3'⟩ := mem_nhdsWithin.1
        (h.cont p (Metric.sphere_subset_closedBall hp) (ho1.mem_nhds h1))
      obtain ⟨l, hl, hl'⟩ := exists_Ioc_subset_of_mem_nhds
        (c.cont.continuousAt.eventually (ho2.mem_nhds h2)) ⟨0, c.pos⟩
      obtain ⟨s, hs, hsI, hsO⟩ := hacc p hcl l hl O3 ho3 h3
      obtain ⟨k1, k2⟩ := hsp s hsI
      have : F (primePreimage F (γ s)) ∈ O1 := h3' ⟨hsO, by simp [k1]⟩
      rw [k2] at this
      exact disjoint_left.1 hdis this (hl' ⟨hs.1, hs.2.le⟩)
    · obtain ⟨s, hs, hsI, hsO⟩ := hacc p hcl m hm O hO hpO
      exact ⟨s, hs, _, hsO, hsp s hsI⟩
  obtain ⟨p, hp, hcl⟩ := (isCompact_sphere (0 : ℂ) 1).exists_mapClusterPt_of_frequently hcirc.frequently
  refine ⟨hne, p, mem_sphere_zero_iff_norm.1 hp, (hval p hp hcl).1, ?_⟩
  refine (isCompact_sphere (0 : ℂ) 1).tendsto_nhds_of_unique_mapClusterPt hcirc fun q hq hq' => ?_
  exact acc_unique c h (mem_sphere_zero_iff_norm.1 hq) (mem_sphere_zero_iff_norm.1 hp)
    (hval q hq hq').1 (hval p hp hcl).1 (hval q hq hq').2 (hval p hp hcl).2

end CriticalFK.P112
