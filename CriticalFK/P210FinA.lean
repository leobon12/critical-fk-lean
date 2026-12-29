import CriticalFK.P210Fill
import IGBlueprint.Lib.N19_2Geo

/-! P210 (Lemma 6.5): crosscuts of a given size: if infinitely many lie in the region of a node,
then infinitely many lie in the region of one live child. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace CriticalFK.P210
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_3 IGBlueprint.Lib.N3_2

variable {Ω K : Set Sph} {V g : Sph → ℝ} {x y : Sph} {z : Cvs} {f : SphereMap} {c : Curve} {p : Pocket}

/-- The closed crosscuts off the cells. -/
def CC (Ω K T : Set Sph) : Prop := ∃ (Q : ℝ → Sph) (a b : ℝ), Continuous Q ∧ InjOn Q (Icc 0 1) ∧ (∀ t, Q t ∈ closure Ω) ∧ Exc Ω Q a b ∧
  Disjoint (Q '' Ioo a b) K ∧ T = Q '' Icc a b

theorem CC.props {T : Set Sph} (h : CC Ω K T) : ∃ S : Set Sph, S ⊆ Ω ∧ S.Nonempty ∧ IsPreconnected S ∧ Disjoint S K ∧ closure S = T ∧ S = T ∩ Ω := by
  obtain ⟨Q, a, b, hQ, hi, hcl, he, hK, rfl⟩ := h
  refine ⟨Q '' Ioo a b, by rintro _ ⟨t, ht, rfl⟩; exact he.inside t ht, (nonempty_Ioo.2 he.lt).image _, ioo_conn hQ, hK, ioo_closure hQ he.lt, ?_⟩
  ext w
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨⟨t, Ioo_subset_Icc_self ht, rfl⟩, he.inside t ht⟩
  · rintro ⟨⟨t, ht, rfl⟩, hin⟩; exact ⟨t, he.inner ht hin, rfl⟩

theorem small_diam {T : Set Sph} {δ : ℝ} (hn : T.Nonempty) (h : ∀ u ∈ T, ∀ v ∈ T, sdist u v ≤ δ) : sDiam T ≤ δ := by
  obtain ⟨u, hu⟩ := hn
  exact csSup_le ⟨_, u, hu, u, hu, rfl⟩ (by rintro _ ⟨v, hv, w, hw, rfl⟩; exact h v hv w hw)

/-- Near a point the values of a map on the closed half-plane are close. -/
theorem close_at {G : SphereMap} (hG : ContinuousOn G (closure half)) {w : Sph} (hw : w ∈ closure half) {ε : ℝ} (hε : 0 < ε) :
    ∃ N, IsOpen N ∧ w ∈ N ∧ ∀ u ∈ N, u ∈ closure half → ∀ v ∈ N, v ∈ closure half → sdist (G u) (G v) ≤ ε := by
  have h1 : IsOpen {u | sdist (G w) u < ε / 2} := isOpen_lt (N12_2Fin.sdist_cont _) continuous_const
  have h2 : G ⁻¹' {u | sdist (G w) u < ε / 2} ∈ 𝓝[closure half] w := (hG w hw).preimage_mem_nhdsWithin (h1.mem_nhds (by
    show sdist (G w) (G w) < ε / 2; rw [CurveBorel.sdist_self]; positivity))
  obtain ⟨N, hN, hwN, hsub⟩ := mem_nhdsWithin.1 h2
  refine ⟨N, hN, hwN, fun u hu hu' v hv hv' => ?_⟩
  have k1 : sdist (G w) (G u) < ε / 2 := hsub ⟨hu, hu'⟩
  have k2 : sdist (G w) (G v) < ε / 2 := hsub ⟨hv, hv'⟩
  have := CurveBorel.sdist_triangle (G u) (G w) (G v)
  rw [CurveBorel.sdist_comm (G u) (G w)] at this
  linarith

/-- The large crosscuts in the region of a node. -/
def Big (Ω K : Set Sph) (f : SphereMap) (z : Cvs) (ε : ℝ) (n : ℕ) (i : Idx n) : Set (Set Sph) :=
  {T | CC Ω K T ∧ ε ≤ sDiam T ∧ T ∩ Ω ⊆ f '' (cht z n i '' half)}

theorem child_half {n : ℕ} {i : Idx n} (h : Nice z) (hi : ok z n i) (hl : (ty n i).live) {m : ℕ} (hm : val (ty n i) (z n i) m) :
    cht z (n + 1) (i, m) '' half = cht z n i '' onSphere (poc (z n i) m).dom := by
  have hc := (h.fit hl).1
  have hv := hm
  unfold val at hv
  rw [ite_eq_left hl] at hv
  show (cht z n i ∘ sch (ty n i) (z n i) m) '' half = _
  rw [Set.image_comp, ← (sch_cht (fun _ => hc) hm).pt_reg]
  unfold sch
  rw [ite_eq_left hl, Cht.reg_pocket (poc_of hc hv.1)]
  rfl

theorem Rt.big_step (h : Rt Ω K V g x y z f) {ε : ℝ} (hε : 0 < ε) {n : ℕ} {i : Idx n} (hi : ok z n i) (hl : (ty n i).live) (hinf : (Big Ω K f z ε n i).Infinite) :
    ∃ m, P210.val (ty n i) (z n i) m ∧ (cty (ty n i) m).live ∧ (Big Ω K f z ε (n + 1) (i, m)).Infinite ∧ (poc (z n i) m).ofChord (z n i) ∧
      cty (ty n i) m = (ty n i).ct (poc (z n i) m).side := by
  have hN := h.nice
  have hfit := hN.fit hl
  have hc := hfit.1
  have hF := hN.cht hi
  set G : SphereMap := f ∘ cht z n i with hGd
  have hGc : ContinuousOn G (closure half) := h.cont.comp hF.cont hF.maps_cl
  have hGi : InjOn G (closure half) := fun u hu v hv e => hF.inj hu hv (h.inj (hF.maps_cl hu) (hF.maps_cl hv) e)
  have hGhalf : G '' half ⊆ Ω := by rw [← h.im, Set.image_comp]; exact image_mono hF.maps.image_subset
  -- the crosscuts on the curve of the node
  set R : ℝ → Sph := f ∘ ncv z n i with hRd
  have hclR := ncv_cl hN hi hl
  have hRc : Continuous R := h.cont.comp_continuous (ncv_cont hN hi hl) hclR
  have hRi : InjOn R (Icc 0 1) := fun u hu v hv e' => ncv_inj hN hi hl hu hv (h.inj (hclR u) (hclR v) e')
  have hR0 : R 0 ∉ Ω := fun h' => (ncv_ends hN hi hl).1 ((h.mem_iff (hclR 0)).1 h')
  have hR1 : R 1 ∉ Ω := fun h' => (ncv_ends hN hi hl).2 ((h.mem_iff (hclR 1)).1 h')
  have hA := fin_exc (Ω := Ω) hRc hRi hε
  -- the large pockets
  choose! U hUo hUm hUs using fun t (ht : (z n i).run t ∈ closure half) => close_at (G := G) hGc ht (half_pos hε)
  have hrun := run_cl hN hi hl
  have hD := fun s : Side => big_finite hc s (U := U) fun t _ => (hUo t (hrun t)).mem_nhds (hUm t (hrun t))
  by_contra hcon
  push Not at hcon
  have hfin : ∀ m, P210.val (ty n i) (z n i) m → (cty (ty n i) m).live → (poc (z n i) m).ofChord (z n i) →
      cty (ty n i) m = (ty n i).ct (poc (z n i) m).side → (Big Ω K f z ε (n + 1) (i, m)).Finite := fun m h1 h2 h3 h4 => by
    by_contra h5
    exact hcon m h1 h2 h5 h3 h4
  refine hinf ((hA.union (((hD .left).union (hD .right)).biUnion (t := fun D => {T | T ∈ Big Ω K f z ε n i ∧ T ∩ Ω ⊆ G '' onSphere D ∧ ∃ p : Pocket, p.ofChord (z n i) ∧ p.dom = D})
    fun D _ => ?_)).subset fun T hT => ?_)
  · by_cases hp : ∃ p : Pocket, p.ofChord (z n i) ∧ p.dom = D
    swap
    · refine Set.finite_empty.subset fun T hT => (hp hT.2.2).elim
    obtain ⟨p, hp, rfl⟩ := hp
    obtain ⟨m, hm, hm1, hm2, hm3, -, -, hm4⟩ := child_of hl hc hp
    have e1 : G '' onSphere p.dom = f '' (cht z (n + 1) (i, m) '' half) := by
      rw [child_half hN hi hl hm, hm2, hGd, Set.image_comp]
    by_cases hlm : (cty (ty n i) m).live
    · refine (hfin m hm hlm hm1 (by rw [hm3]; exact hm4)).subset fun T hT => ⟨hT.1.1, hT.1.2.1, ?_⟩
      rw [← e1]; exact hT.2.1
    · refine Set.finite_empty.subset fun T hT => ?_
      obtain ⟨S, h1, ⟨w, hw⟩, -, h2, -, h3⟩ := hT.1.1.props
      obtain ⟨σ, hσ⟩ := not_live hlm
      have h4 : w ∈ f '' (cht z (n + 1) (i, m) '' half) := by rw [← e1]; exact hT.2.1 (h3 ▸ hw)
      have h5 : f '' (cht z (n + 1) (i, m) '' half) ⊆ K := by
        rw [← h.cells]; exact image_mono (cell_sph hN (m := n + 1) (j := (i, m)) ⟨hi, hm⟩ hσ)
      exact (disjoint_left.1 h2 hw (h5 h4)).elim
  · obtain ⟨S, h1, h2, h3, h4, h5, h6⟩ := hT.1.props
    have hSG : S ⊆ G '' half := by rw [h6, hGd, Set.image_comp]; exact hT.2.2
    set S0 : Set Sph := Function.invFunOn G (closure half) '' S with hS0
    have hinv : ∀ w ∈ S, Function.invFunOn G (closure half) w ∈ half ∧ G (Function.invFunOn G (closure half) w) = w := fun w hw => by
      obtain ⟨v, hv, rfl⟩ := hSG hw
      rw [hGi.leftInvOn_invFunOn (subset_closure hv)]; exact ⟨hv, rfl⟩
    have hS0h : S0 ⊆ half := by rintro _ ⟨w, hw, rfl⟩; exact (hinv w hw).1
    have hGS : G '' S0 = S := by
      rw [hS0, image_image]; exact (image_congr fun w hw => (hinv w hw).2).trans (image_id' S)
    have hS0c : IsPreconnected S0 := h3.image _ ((inv_cont hGc hGi).mono (hSG.trans (image_mono subset_closure)))
    have hS0d : Disjoint (cht z n i '' S0) (pt '' cls z) := disjoint_left.2 (by
      rintro _ ⟨w, hw, rfl⟩ hk
      refine disjoint_left.1 h4 (show f (cht z n i w) ∈ S from hGS ▸ mem_image_of_mem G hw) ?_
      rw [← h.cells]; exact mem_image_of_mem f hk)
    by_cases hmeet : (S0 ∩ (z n i).trace).Nonempty
    · left
      have h7 := on_curve hN hi hl hS0c hS0h hS0d hmeet
      obtain ⟨Q, a, b, hQ, hQi, hQcl, he, hQK, hTQ⟩ := hT.1
      have hSQ : S = Q '' Ioo a b := by
        rw [h6, hTQ]
        ext w
        constructor
        · rintro ⟨⟨t, ht, rfl⟩, hin⟩; exact ⟨t, he.inner ht hin, rfl⟩
        · rintro ⟨t, ht, rfl⟩; exact ⟨⟨t, Ioo_subset_Icc_self ht, rfl⟩, he.inside t ht⟩
      obtain ⟨v, w, h8, h9, -⟩ := path_exc h.opn hRc hRi hR0 hR1 hQ hQi he (by
        rw [← hSQ, ← hGS]
        rintro _ ⟨u, hu, rfl⟩
        obtain ⟨t, ht, rfl⟩ := h7 hu
        exact ⟨t, ht, rfl⟩)
      refine ⟨v, w, h8, ?_, hT.2.1⟩
      rw [hTQ, ← ioo_closure hQ he.lt, ← ioo_closure hRc h8.lt, h9]
    · right
      obtain ⟨p, hp, h7, -⟩ := off_curve hN hi hl hS0c (h2.image _) (hS0h.trans subset_closure) (by rwa [inter_eq_left.2 hS0h])
        (disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hmeet))
      have h8 : S0 ⊆ onSphere p.dom := fun w hw => (h7 hw).resolve_right fun hb => base_half hp hb (hS0h hw)
      have h9 : ∀ t ∈ sideContacts p.side (z n i), ¬ closure (onSphere p.dom) ⊆ U t := fun t _ hsub => by
        have h10 : T ⊆ G '' closure S0 := by
          rw [← h5, ← hGS]
          exact closure_minimal (image_mono subset_closure)
            ((isClosed_closure.isCompact).image_of_continuousOn (hGc.mono (closure_mono hS0h))).isClosed
        have h11 : sDiam T ≤ ε / 2 := by
          refine small_diam (h2.mono (h5 ▸ subset_closure)) fun u hu v hv => ?_
          obtain ⟨u', hu', rfl⟩ := h10 hu
          obtain ⟨v', hv', rfl⟩ := h10 hv
          exact hUs t (hrun t) u' (hsub (closure_mono h8 hu')) (closure_mono hS0h hu') v' (hsub (closure_mono h8 hv')) (closure_mono hS0h hv')
        linarith [hT.2.1]
      refine mem_iUnion₂.2 ⟨p.dom, ?_, hT, by rw [← h6, ← hGS]; exact image_mono h8, p, hp, rfl⟩
      cases hs : p.side
      · exact Or.inl ⟨p, hp, hs, rfl, hs ▸ h9⟩
      · exact Or.inr ⟨p, hp, hs, rfl, hs ▸ h9⟩

end CriticalFK.P210
