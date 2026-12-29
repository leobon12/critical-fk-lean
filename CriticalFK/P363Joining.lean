import CriticalFK.P363Ends
import CriticalFK.P369Geometry

/-! P363. E9.3, joining of certificates at a small separating circuit, and continuity of `F_U`. -/
noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P363
open S17

variable {Ω : Type*} {O : Window} {W : ℕ → Type*}

/-- A reference curve of finite length gives a certificate protected by its own image. -/
theorem certificate_of_curve {E : PassageData Ω O W} (hE : E.WalkLaws) {ω : Ω} {d : P02.Distance O}
    {C : ℝ≥0} (hC : UpperAt E d C ω) (p : C(unitInterval, O)) (hne : p 0 ≠ p 1) {l : ℝ≥0}
    (hl : P02.curveLength d p = l) :
    ProtectedCertificate E ω (range p) (p 0) (p 1) (C * l) := by
  refine (certificate_iff_free hE ω _ _ _ _).2
    ⟨isCompact_range p.continuous, mem_range_self 0, mem_range_self 1, ?_⟩
  intro V hV hKV ε η hε hη
  have hf := P372.strictlyFollows_oneTube (A := Metric.ball (p 0) ε) (B := Metric.ball (p 1) ε)
    Metric.isOpen_ball Metric.isOpen_ball hV (p := p) (Metric.mem_ball_self (by exact_mod_cast hε))
    (Metric.mem_ball_self (by exact_mod_cast hε)) (fun t => hKV (mem_range_self t))
  filter_upwards [hC p ⟨0, 1, hne⟩ (hl ▸ ENNReal.coe_lt_top) _ hf η hη] with j ⟨w, hw, hF, hc⟩
  obtain ⟨h0, h1, hr⟩ := P372.follows_oneTube hF
  exact ⟨w, hw, h0, h1, range_subset_iff.2 hr, by rw [hl] at hc; exact_mod_cast hc⟩

theorem F_U_le_internal {E : PassageData Ω O W} (hE : E.WalkLaws) {ω : Ω} {d : P02.Distance O}
    {C : ℝ≥0} (hC : UpperAt E d C ω) {U : Set O} {x y : O}
    (hfin : P02.internalDistance d U x y < ∞) :
    F_U E ω U x y ≤ (C : ℝ≥0∞) * P02.internalDistance d U x y := by
  by_cases hxy : x = y
  · subst hxy; simp [F_U_self]
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  -- a curve whose excess length costs at most δ
  obtain ⟨ρ, hρ, hρδ⟩ : ∃ ρ : ℝ≥0, 0 < ρ ∧ C * ρ ≤ δ := by
    refine ⟨δ / (C + 1), by positivity, ?_⟩
    rw [mul_div_assoc', div_le_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_right (le_add_of_nonneg_right zero_le_one) δ
  have h : P02.internalDistance d U x y < P02.internalDistance d U x y + ρ :=
    ENNReal.lt_add_right hfin.ne (by exact_mod_cast hρ.ne')
  conv_lhs at h => unfold P02.internalDistance
  simp only [iInf_lt_iff] at h
  obtain ⟨p, rfl, rfl, hp, hl⟩ := h
  have hlt : P02.curveLength d p < ∞ := hl.trans_le le_top
  lift P02.curveLength d p to ℝ≥0 using hlt.ne with l hl'
  have hc := certificate_of_curve hE hC p hxy hl'.symm
  refine (F_U_le_certificate E ω U _ _ _
    ⟨_, isCompact_range p.continuous, range_subset_iff.2 hp, hc⟩).trans ?_
  rw [ENNReal.coe_mul]
  refine (mul_le_mul_right hl.le _).trans ?_
  rw [mul_add]
  exact add_le_add le_rfl (by exact_mod_cast hρδ)

theorem internal_component_lt_top {d : P02.Distance O} (hd : P02.IsLocalLengthMetric d)
    {U : Set O} (hU : IsOpen U) {x y z : O} (hy : y ∈ connectedComponentIn U x)
    (hz : z ∈ connectedComponentIn U x) : P02.internalDistance d U y z < ∞ := by
  have : LocallyConnectedSpace O := O.isOpen.locallyConnectedSpace
  obtain ⟨p, h0, h1, hp, hl⟩ := P372.exists_finite_curve hd hU.connectedComponentIn
    isPreconnected_connectedComponentIn hy hz
  exact lt_of_le_of_lt (iInf_le_of_le p (iInf_le_of_le h0 (iInf_le_of_le h1
    (iInf_le_of_le (fun t => connectedComponentIn_subset U x (hp t)) le_rfl)))) hl

/-- E9.3. No hypotheses. -/
theorem E9_3_of : S17.E9_3 := by
  intro Ω _ O W μ E D hE _ hD C hC
  filter_upwards [hD, hC] with ω hd hu U hU x y hxy
  exact F_U_le_internal hE.1.1 hu
    (internal_component_lt_top hd hU (mem_connectedComponentIn hxy.1) hxy.2)

/-- A walk from the central hole to the outside of the shell has a common vertex with the circuit. -/
theorem exists_common_vertex {E : PassageData Ω O W} (hE : Splicing E) {ω : Ω} {j : ℕ}
    {u c : W j} (hu : E.available ω j u) (hc : E.available ω j c) {y : O} {r R : ℝ}
    (hs : Surrounds (E.draw ω j c) y.1 r R) {p : C(unitInterval, O)}
    (hp : range p ⊆ range (E.draw ω j u)) (h0 : dist (p 0) y < r) (h1 : R < dist (p 1) y) :
    ∃ a b, a ≤ E.edges ω j u ∧ b ≤ E.edges ω j c ∧
      E.vertex ω j u a = E.vertex ω j c b := by
  refine hE.2.2.1 ω j u c hu hc ?_
  obtain ⟨s, t, hst⟩ := hs.2.2.2.2 ⟨fun s => (p s).1, continuous_subtype_val.comp p.continuous⟩ h0 h1
  have : p s = E.draw ω j c t := Subtype.ext hst
  exact ⟨p s, hp (mem_range_self s), this ▸ mem_range_self t⟩

/-- Part of a circuit between two of its vertices, in either direction. -/
theorem exists_arc {E : PassageData Ω O W} (hE : E.WalkLaws) {ω : Ω} {j : ℕ} {c : W j}
    (hc : E.available ω j c) {a b : ℕ} (ha : a ≤ E.edges ω j c) (hb : b ≤ E.edges ω j c) :
    ∃ v : W j, E.available ω j v ∧ E.draw ω j v 0 = E.vertex ω j c a ∧
      E.draw ω j v 1 = E.vertex ω j c b ∧ range (E.draw ω j v) ⊆ range (E.draw ω j c) ∧
      E.edges ω j v ≤ E.edges ω j c := by
  have L := (hE ω j c hc).2.2.1
  rcases le_total a b with hab | hab
  · obtain ⟨h1, h2, h3, h4, h5⟩ := L a b hab hb
    exact ⟨_, h1, h3, h4, h5, by omega⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := L b a hab ha
    obtain ⟨g1, g2, g3, g4, g5⟩ := (hE ω j _ h1).2.2.2
    exact ⟨_, g1, g3.trans h4, g4.trans h3, g5.trans_subset h5, by omega⟩

theorem cost_le_add {E : PassageData Ω O W} (hpos : E.PositiveUnits) {ω : Ω} {j : ℕ}
    {w u c v : W j} (h : E.edges ω j w ≤ E.edges ω j u + E.edges ω j c + E.edges ω j v) :
    E.cost ω j w ≤ E.cost ω j u + E.cost ω j c + E.cost ω j v := by
  have hT := hpos j
  unfold PassageData.cost
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← add_div, ← add_div]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (by exact_mod_cast h) hT.le)

/-- Joining: budgets add exactly, protections are united. -/
theorem certificate_join {E : PassageData Ω O W} (hE : Splicing E) (hpos : E.PositiveUnits) {ω : Ω}
    (hS : SmallCircuitsAt E ω) {K₁ K₂ : Set O} {x y z : O} {t u : ℝ≥0} (hxy : x ≠ y) (hyz : y ≠ z)
    (h₁ : ProtectedCertificate E ω K₁ x y t) (h₂ : ProtectedCertificate E ω K₂ y z u) :
    ProtectedCertificate E ω (K₁ ∪ K₂) x z (t + u) := by
  obtain ⟨hK₁, hx, hy, h₁⟩ := (certificate_iff_free hE.1.1 ω _ _ _ _).1 h₁
  obtain ⟨hK₂, -, hz, h₂⟩ := (certificate_iff_free hE.1.1 ω _ _ _ _).1 h₂
  refine (certificate_iff_free hE.1.1 ω _ _ _ _).2 ⟨hK₁.union hK₂, .inl hx, .inr hz, ?_⟩
  intro V hV hKV ε η hε hη
  have hη3 : 0 < η / 3 := by positivity
  have hdx := dist_pos.2 hxy
  have hdz := dist_pos.2 hyz.symm
  obtain ⟨r, R, hr, hrR, hRm, hcirc⟩ := hS y V hV (hKV (.inl hy))
    (min (η / 3 : ℝ≥0) (min (dist x y) (dist z y)))
    (lt_min (by exact_mod_cast hη3) (lt_min hdx hdz))
  have hR := lt_min_iff.1 hRm
  have hR' := lt_min_iff.1 hR.2
  -- endpoint loss: at most ε, less than r, and it keeps x and z outside
  have hε' : 0 < min ε (min ⟨r, hr.le⟩ ⟨R, (hr.trans hrR).le⟩) :=
    lt_min hε (lt_min hr (hr.trans hrR))
  have e1 : ((min ε (min ⟨r, hr.le⟩ ⟨R, (hr.trans hrR).le⟩) : ℝ≥0) : ℝ) ≤ ε := by
    exact_mod_cast min_le_left _ _
  have e2 : ((min ε (min ⟨r, hr.le⟩ ⟨R, (hr.trans hrR).le⟩) : ℝ≥0) : ℝ) ≤ r :=
    NNReal.coe_le_coe.2 ((min_le_right _ _).trans (min_le_left _ _))
  have e3 : ((min ε (min ⟨r, hr.le⟩ ⟨R, (hr.trans hrR).le⟩) : ℝ≥0) : ℝ) ≤ R :=
    NNReal.coe_le_coe.2 ((min_le_right _ _).trans (min_le_right _ _))
  filter_upwards [h₁ V hV (subset_union_left.trans hKV) _ _ hε' hη3,
    h₂ V hV (subset_union_right.trans hKV) _ _ hε' hη3, hcirc]
    with j ⟨p, hp, p0, p1, pr, pc⟩ ⟨q, hq, q0, q1, qr, qc⟩ ⟨c, hc, _, cs, cr, cc⟩
  obtain ⟨a, a', ha, ha', haa⟩ := exists_common_vertex hE hp hc cs
    (p := (E.draw ω j p).comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩)
    (range_subset_iff.2 fun s => mem_range_self _) (by simpa using p1.trans_le e2) (by
      have h1 := dist_triangle_left x y (E.draw ω j p 0)
      have h2 := p0.trans_le e3
      simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, unitInterval.symm_one]
      linarith [hR'.1])
  obtain ⟨b, b', hb, hb', hbb⟩ := exists_common_vertex hE hq hc cs (p := E.draw ω j q)
    Subset.rfl (q0.trans_le e2) (by
      have h1 := dist_triangle_left z y (E.draw ω j q 1)
      have h2 := q1.trans_le e3
      linarith [hR'.2])
  obtain ⟨p', n1, s1, f1, r1⟩ := (hE.1.1 ω j p hp).2.2.1 0 a (Nat.zero_le _) ha
  obtain ⟨q', n2, s2, f2, r2⟩ := (hE.1.1 ω j q hq).2.2.1 b _ hb le_rfl
  obtain ⟨v, hv, s3, f3, r3, n3⟩ := exists_arc hE.1.1 hc ha' hb'
  obtain ⟨w₁, hw₁, m1, g1, g2, g3⟩ := P372.exists_concat hE p' hv (by rw [f1, s3, haa])
  obtain ⟨w, hw, m2, k1, k2, k3⟩ := P372.exists_concat hE hw₁ q' (by rw [g2, f3, s2, hbb])
  refine ⟨w, hw, ?_, ?_, ?_, ?_⟩
  · rw [k1, g1, s1, (hE.1.1 ω j p hp).1]; exact p0.trans_le e1
  · rw [k2, f2, (hE.1.1 ω j q hq).2.1]; exact q1.trans_le e1
  · rw [k3, g3]
    exact union_subset (union_subset (r1.trans pr) (r3.trans cr)) (r2.trans qr)
  · have hcc : E.cost ω j c ≤ ((η / 3 : ℝ≥0) : ℝ≥0∞) := by
      refine cc.le.trans ((ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans ?_)
      rw [ENNReal.ofReal_coe_nnreal]
    refine (cost_le_add hpos (u := p) (c := c) (v := q) (by omega)).trans
      ((add_le_add (add_le_add pc hcc) qc).trans ?_)
    have : t + η / 3 + η / 3 + (u + η / 3) = t + u + η := by
      apply NNReal.coe_injective; push_cast; ring
    exact_mod_cast this.le

/-- The triangle inequality; the edge mesh and divergence of the units are not needed. -/
theorem F_U_triangle {E : PassageData Ω O W} (hE : Splicing E) (hpos : E.PositiveUnits) {ω : Ω}
    (hS : SmallCircuitsAt E ω) (U : Set O) (x y z : O) :
    F_U E ω U x z ≤ F_U E ω U x y + F_U E ω U y z := by
  by_cases hxy : x = y
  · subst hxy; simp [F_U_self]
  by_cases hyz : y = z
  · subst hyz; simp [F_U_self]
  have key : ∀ t u : ℝ≥0, CertificateBudget E ω U x y t → CertificateBudget E ω U y z u →
      F_U E ω U x z ≤ (t : ℝ≥0∞) + u := by
    rintro t u ⟨K₁, hK₁, h₁U, h₁⟩ ⟨K₂, hK₂, h₂U, h₂⟩
    exact_mod_cast F_U_le_certificate E ω U x z (t + u) ⟨_, hK₁.union hK₂, union_subset h₁U h₂U,
      certificate_join hE hpos hS hxy hyz h₁ h₂⟩
  rw [← tsub_le_iff_left]
  conv_rhs => rw [F_U, ite_eq_right hyz]
  refine le_iInf₂ fun u hu => ?_
  rw [tsub_le_iff_right, ← tsub_le_iff_left]
  conv_rhs => rw [F_U, ite_eq_right hxy]
  refine le_iInf₂ fun t ht => ?_
  rw [tsub_le_iff_left, add_comm]
  exact key t u ht hu

/-- L9.4, joining. No hypotheses. -/
theorem L9_4_join_of : S17.L9_4_join :=
  fun _ _ _ _ hE hpos _ _ _ hS U _ x y z => F_U_triangle hE hpos hS U x y z

theorem internal_tendsto {d : P02.Distance O} (hd : P02.IsLocalLengthMetric d) {U : Set O}
    (hU : IsOpen U) {y : O} (hy : y ∈ U) :
    Tendsto (fun z => P02.internalDistance d U y z) (𝓝 y) (𝓝 0) := by
  obtain ⟨N, hN, -, hloc⟩ := P02.internalDistance_locally_eq d hd U hU y hy
  have h : Tendsto (fun z => d (y, z)) (𝓝 y) (𝓝 0) := by
    have := (d.continuous.comp (continuous_const.prodMk continuous_id)).tendsto (x := y)
      (f := fun z => d (y, z))
    rwa [hd.metric.1] at this
  refine h.congr' ?_
  filter_upwards [hN] with z hz
  exact (hloc y (mem_of_mem_nhds hN) z hz).symm

/-- L9.4, continuity. No hypotheses. -/
theorem L9_4_continuity_of : S17.L9_4_continuity := by
  intro Ω _ O W μ E D hE hpos _ hD C hC
  filter_upwards [hD, hC] with ω ⟨hd, _, hS⟩ hu U hU x _
  have hfin : ∀ y ∈ connectedComponentIn U x, ∀ z ∈ connectedComponentIn U x,
      F_U E ω U y z < ∞ := fun y hy z hz => by
    have h := internal_component_lt_top hd hU hy hz
    exact (F_U_le_internal hE.1.1 hu h).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top h)
  have hcont : ContinuousOn (fun p : O × O => F_U E ω U p.1 p.2)
      ((connectedComponentIn U x) ×ˢ (connectedComponentIn U x)) := by
    rintro ⟨y, z⟩ ⟨hy, hz⟩
    have hF := (hfin y hy z hz).ne
    have small : ∀ v ∈ connectedComponentIn U x,
        Tendsto (fun v' => F_U E ω U v v') (𝓝[connectedComponentIn U x] v) (𝓝 0) := by
      intro v hv
      have h1 : Tendsto (fun v' => (C : ℝ≥0∞) * P02.internalDistance (D ω) U v v')
          (𝓝[connectedComponentIn U x] v) (𝓝 0) := by
        have := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞))
          (internal_tendsto hd hU (connectedComponentIn_subset U x hv)) (Or.inr ENNReal.coe_ne_top)
        rw [mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
        (Eventually.of_forall fun _ => bot_le) ?_
      filter_upwards [self_mem_nhdsWithin] with v' hv'
      exact F_U_le_internal hE.1.1 hu (internal_component_lt_top hd hU hv hv')
    have he : Tendsto (fun p : O × O => F_U E ω U y p.1 + F_U E ω U z p.2)
        (𝓝[(connectedComponentIn U x) ×ˢ (connectedComponentIn U x)] (y, z)) (𝓝 0) := by
      rw [nhdsWithin_prod_eq]
      simpa using ((small y hy).comp tendsto_fst).add ((small z hz).comp tendsto_snd)
    have hlow : Tendsto (fun p : O × O => F_U E ω U y z - (F_U E ω U y p.1 + F_U E ω U z p.2))
        (𝓝[(connectedComponentIn U x) ×ˢ (connectedComponentIn U x)] (y, z))
        (𝓝 (F_U E ω U y z)) := by
      simpa using ENNReal.Tendsto.sub (tendsto_const_nhds (x := F_U E ω U y z)) he (Or.inl hF)
    have hupp : Tendsto (fun p : O × O => F_U E ω U y z + (F_U E ω U y p.1 + F_U E ω U z p.2))
        (𝓝[(connectedComponentIn U x) ×ˢ (connectedComponentIn U x)] (y, z))
        (𝓝 (F_U E ω U y z)) := by
      simpa using (tendsto_const_nhds (x := F_U E ω U y z)).add he
    have tri := F_U_triangle hE hpos hS U
    have sym := F_U_symm hE.1.1 ω U
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hupp (fun p => ?_) (fun p => ?_)
    · change F_U E ω U y z - (F_U E ω U y p.1 + F_U E ω U z p.2) ≤ F_U E ω U p.1 p.2
      rw [tsub_le_iff_left]
      calc F_U E ω U y z ≤ F_U E ω U y p.1 + (F_U E ω U p.1 p.2 + F_U E ω U p.2 z) :=
            (tri _ p.1 _).trans (add_le_add le_rfl (tri _ p.2 _))
        _ = _ := by rw [sym p.2 z]; ring
    · change F_U E ω U p.1 p.2 ≤ F_U E ω U y z + (F_U E ω U y p.1 + F_U E ω U z p.2)
      calc F_U E ω U p.1 p.2 ≤ F_U E ω U p.1 y + (F_U E ω U y z + F_U E ω U z p.2) :=
            (tri _ y _).trans (add_le_add le_rfl (tri _ z _))
        _ = _ := by rw [sym p.1 y]; ring
  refine ⟨fun y hy z hz => ⟨hfin y hy z hz, F_U_symm hE.1.1 ω U y z⟩, hcont, fun K hK hKC => ?_⟩
  refine hK.uniformContinuousOn_of_continuous ?_
  intro p hp
  exact (ENNReal.tendsto_toReal (hfin _ (hKC hp).1 _ (hKC hp).2).ne).comp
    ((hcont p (hKC hp)).mono_left (nhdsWithin_mono _ hKC))

end CriticalFK.P363
