import CriticalFK.P225Match
import CriticalFK.P225Accessible
import IGBlueprint.Lib.N11_1FinFinA

/-!
# P225: the protected part of the true path is a prefix of the reader's path

`Tail.prefix_of`: when the two paths stop following each other, the protection has ended or the artificial path has left the range.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace CriticalFK.P225

open IGBlueprint IGBlueprint.Lib S11
open IGBlueprint.Lib.N42_1Fin (Reg)
open IGBlueprint.Lib.N59_1Fin (Param)
open IGBlueprint.Lib.N11_1FinFin (upTo upTo_clock through_spec prefix_upTo upTo_one)
open IGBlueprint.Lib.N72_8Fin.Tsn (StS Fol)
open IGBlueprint.Lib.N62_4 (openingWord)
open QuantumZipper (Hbar)

/-- A strictly increasing continuous function on `[0, r)` extends to `[0, r]`. -/
theorem exists_close {ς : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (hc : ContinuousOn ς (Ico 0 r)) (hm : StrictMonoOn ς (Ico 0 r))
    (hb : MapsTo ς (Ico 0 r) (Ico 0 1)) : ∃ ς' : ℝ → ℝ, EqOn ς' ς (Ico 0 r) ∧ ContinuousOn ς' (Icc 0 r) ∧ StrictMonoOn ς' (Icc 0 r) ∧
      MapsTo ς' (Icc 0 r) (Icc 0 1) := by
  set c := sSup (ς '' Ico 0 r) with hcd
  have hne : (ς '' Ico 0 r).Nonempty := ⟨_, 0, ⟨le_rfl, hr⟩, rfl⟩
  have hbd : BddAbove (ς '' Ico 0 r) := ⟨1, by rintro _ ⟨s, hs, rfl⟩; exact (hb hs).2.le⟩
  have hlt : ∀ s ∈ Ico 0 r, ς s < c := fun s hs => by
    have h1 : (s + r) / 2 ∈ Ico 0 r := ⟨by linarith [hs.1, hs.2], by linarith [hs.2]⟩
    exact (hm hs h1 (by linarith [hs.2])).trans_le (le_csSup hbd ⟨_, h1, rfl⟩)
  have hlim : Tendsto ς (𝓝[Ico 0 r] r) (𝓝 c) := by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · obtain ⟨_, ⟨s, hs, rfl⟩, h1⟩ := exists_lt_of_lt_csSup hne ha
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hs.2)] with t ht hst
      exact h1.trans (hm hs ht hst)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hlt t ht).trans ha
  let ς' : ℝ → ℝ := fun s => if s < r then ς s else c
  have h1 : EqOn ς' ς (Ico 0 r) := fun s hs => ite_eq_left hs.2
  have h2 : ς' r = c := ite_eq_right (lt_irrefl r)
  have hsm : StrictMonoOn ς' (Icc 0 r) := fun a ha b hb' hab => by
    have ha' : a ∈ Ico 0 r := ⟨ha.1, hab.trans_le hb'.2⟩
    rcases hb'.2.eq_or_lt with h | h
    · subst h; rw [h1 ha', h2]; exact hlt a ha'
    · rw [h1 ha', h1 ⟨hb'.1, h⟩]; exact hm ha' ⟨hb'.1, h⟩ hab
  refine ⟨ς', h1, fun s hs => ?_, hsm, fun s hs => ?_⟩
  · rcases hs.2.eq_or_lt with h | h
    · subst h
      have h3 : Icc 0 s = insert s (Ico 0 s) := (Ico_insert_right hs.1).symm
      rw [h3]
      refine ContinuousWithinAt.insert ?_
      show Tendsto ς' (𝓝[Ico 0 s] s) (𝓝 (ς' s))
      rw [h2]
      exact hlim.congr' (eventually_mem_nhdsWithin.mono fun t ht => (h1 ht).symm)
    · have h3 : ContinuousWithinAt ς' (Ico 0 r) s := (hc s ⟨hs.1, h⟩).congr h1 (h1 ⟨hs.1, h⟩)
      refine h3.mono_of_mem_nhdsWithin ?_
      exact mem_nhdsWithin.2 ⟨Iio r, isOpen_Iio, h, fun t ht => ⟨ht.2.1, ht.1⟩⟩
  · rcases hs.2.eq_or_lt with h | h
    · rw [h, h2]
      exact ⟨(hb ⟨le_rfl, hr⟩).1.trans (hlt 0 ⟨le_rfl, hr⟩).le, csSup_le hne (by rintro _ ⟨s, hs, rfl⟩; exact (hb hs).2.le)⟩
    · rw [h1 ⟨hs.1, h⟩]; exact ⟨(hb ⟨hs.1, h⟩).1, (hb ⟨hs.1, h⟩).2.le⟩

theorem pre_sub {S O : Set ℂ} (hS : IsPreconnected S) (hO : IsOpen O) (h0 : (S ∩ O).Nonempty) (hf : Disjoint S (frontier O)) : S ⊆ O := by
  intro z hz
  by_contra hn
  have hcov : S ⊆ O ∪ (closure O)ᶜ := fun y hy => by
    by_cases h : y ∈ O
    · exact Or.inl h
    · exact Or.inr fun h1 => disjoint_left.1 hf hy (by rw [hO.frontier_eq]; exact ⟨h1, h⟩)
  obtain ⟨y, -, h1, h2⟩ := hS O (closure O)ᶜ hO isClosed_closure.isOpen_compl hcov h0 ⟨z, hz, (hcov hz).resolve_left hn⟩
  exact h2 (subset_closure h1)

variable {E : Set StS} {V U : Window} {f : SphereMap} {T : ProtectionCode} {p : DirectedPortion} {σ : ℝ} {ψ : SphereMap} {R : Region}
  {X Y : Stage} {u : Word} {g h' : HField} {O O' : Set ℂ}

theorem Tail.prefix_of (hEG : GoSet4 E) (L : Tail E V U f T p σ ψ R Y u g) (hf : T.Fits V U f p σ)
    (H2 : Reg2 T.chart V (closure (onSphere T.rangeWindow)) O O') (hXE : (T.word, (X, h')) ∈ E) (hX : Reg T.word X) (hXl : X.life = ⊤)
    (hXm : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x : ℝ, x ≠ 0 → X.path.run t = realPt x → x ∉ T.word.marks)
    (hpast : ∀ x ∈ u.marks, x ≠ 0 → ψ (realPt x) ∈ p.run '' Icc 0 σ)
    (hfld : restrictField (win (Wr O)) h' = pullAdd (win (Wr O)) (mv T.chart ψ (Wr O')) (fun _ => 0) g) :
    (protectedPortion U f T p σ 1).Prefix ((X.path.map T.chart).through (onSphere T.rangeWindow)ᶜ) := by
  have C := L.chg hf H2
  have M := L.match4 hf H2 hfld
  obtain ⟨h0J, h00⟩ := L.zero_mem hf H2
  have hz := L.mvS_zero hf H2
  obtain ⟨i1, i2, i3⟩ := inner H2.opn' H2.sub
  have hJ : Jr O ⊆ Jr O' := fun x ⟨h1, r, hr, h2⟩ => ⟨H2.sub (subset_closure h1), r, hr, h2.trans i1⟩
  obtain ⟨x0, x1, xh, xs, -⟩ := hX.path_facts (hXl ▸ ENNReal.zero_lt_top) hXl
  obtain ⟨y0, y1, yh, ys, -⟩ := L.reg.path_facts (L.life ▸ ENNReal.zero_lt_top) L.life
  obtain ⟨hσ0, hσ1, hsimple, hsrc, ⟨hA, hA0, hAp⟩, hready, hw, hrV, hmatch, -, -, -, htar, hcomp, hinc⟩ := hf
  obtain ⟨r, hr, ς, hς0, hFol, hex⟩ := follow4 hEG hXE L.mem ys y1 M h0J h00 L.head
  obtain ⟨ξ, hξ⟩ := L.par
  obtain ⟨hςc, hςm, hςb, hrun⟩ := hFol
  obtain ⟨ς', e1, c1, m1, b1⟩ := exists_close hr.1 hςc hςm hςb
  have h0r : (0 : ℝ) ∈ Icc 0 r := ⟨le_rfl, hr.1.le⟩
  have hrr : r ∈ Icc 0 r := ⟨hr.1.le, le_rfl⟩
  have hs0 : ς' 0 = 0 := (e1 ⟨le_rfl, hr.1⟩).trans hς0
  have hI : Icc 0 r ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hr.2
  let θ : ℝ → ℝ := fun s => ξ (ς' s)
  have θ0 : θ 0 = σ := by show ξ (ς' 0) = σ; rw [hs0, hξ.zero]
  have θm : StrictMonoOn θ (Icc 0 r) := fun a ha b hb hab => hξ.mono (b1 ha) (b1 hb) (m1 ha hb hab)
  have θc : ContinuousOn θ (Icc 0 r) := hξ.cont.comp c1 b1
  have θb : ∀ s ∈ Icc 0 r, θ s ∈ Icc σ 1 := fun s hs => by
    rw [← hξ.zero, ← hξ.one]
    exact ⟨hξ.mono.monotoneOn ⟨le_rfl, zero_le_one⟩ (b1 hs) (b1 hs).1, hξ.mono.monotoneOn (b1 hs) ⟨zero_le_one, le_rfl⟩ (b1 hs).2⟩
  let F : ℝ → Sph := fun s => T.chart (X.path.run s)
  have hXc := N17_2Window.continuous_run X.path
  have hYc := N17_2Window.continuous_run Y.path
  have hpc := N17_2Window.continuous_run p
  have hXh : ∀ s ∈ Icc (0 : ℝ) 1, X.path.run s ∈ closure half := fun s hs => xh ⟨s, hs, rfl⟩
  have hFc : ContinuousOn F (Icc 0 1) := hA.2.comp hXc.continuousOn hXh
  -- the points where the coordinate change is used
  have hpt : ∀ z ∈ Wr O ∪ Complex.ofReal '' (Jg T.chart ψ (Wr O') (Jr O) T.word u),
      z ∈ Wr O' ∪ Complex.ofReal '' Jr O' ∧ pt (mv T.chart ψ (Wr O') z) = mvS T.chart ψ (Wr O') z ∧
        ψ (pt (mv T.chart ψ (Wr O') z)) = T.chart (pt z) := by
    rintro z (h | ⟨x, hx, rfl⟩)
    · have h1 := i1 h
      refine ⟨Or.inl h1, by rw [C.mvS_eq h1, (C.pt_mv h1).1], ?_⟩
      rw [(C.pt_mv h1).1]; exact (C.pre_mem h1).2
    · have h1 := hJ hx.1
      obtain ⟨h2, h3⟩ := C.mv_real h1 hx.2.1
      have h4 : pt (mv T.chart ψ (Wr O') (x : ℂ)) = mvS T.chart ψ (Wr O') x := by
        rw [← h2]; exact congrArg pt (Complex.ext rfl (by simp [h3]))
      exact ⟨Or.inr ⟨x, h1, rfl⟩, h4, by rw [h4]; exact (C.lim h1).2.2⟩
  have hFp : EqOn F (fun s => p.run (θ s)) (Icc 0 r) := by
    refine Set.EqOn.of_subset_closure (s := Ico 0 r) (fun s hs => ?_) (hFc.mono hI) (hpc.comp_continuousOn θc) Ico_subset_Icc_self
      (by rw [closure_Ico hr.1.ne])
    obtain ⟨z, hz, h1, h2⟩ := hrun s hs
    show T.chart (X.path.run s) = p.run (ξ (ς' s))
    rw [e1 hs, hξ.run _ ⟨(hςb hs).1, (hςb hs).2.le⟩, h1, h2, (hpt z hz).2.2]
  set e := protectionEnd U f T p σ 1 with he
  have heb := protectionEnd_bounds U f T p hσ1.le
  have hsafe := fun t (ht : t ∈ Ico σ e) => protection_safe_before U f T p hσ1.le ht
  -- the matched part covers the protected part
  have hmain : e ≤ θ r := by
    by_contra hcon
    push Not at hcon
    have hcov : ∀ s ∈ Icc 0 r, F s ∈ onSphere T.rangeWindow := fun s hs => by
      rw [hFp hs]
      exact (hsafe _ ⟨(θb s hs).1, (θm.monotoneOn hs hrr hs.2).trans_lt hcon⟩).1
    have hnp : ∀ s ∈ Icc 0 r, X.path.run s ≠ pole := fun s hs h => htar (subset_closure (by
      have := hcov s hs
      rw [show F s = T.chart pole from congrArg T.chart h, hAp] at this; exact this))
    let S : Set ℂ := {z | pt z ∈ X.path.run '' Icc 0 r}
    have hS : IsPreconnected S := (isPreconnected_Icc.image _ hXc.continuousOn).preimage_of_isOpenMap OnePoint.coe_injective
      OnePoint.isOpenEmbedding_coe.isOpenMap (by
        rintro _ ⟨s, hs, rfl⟩
        rcases h : X.path.run s with _ | z
        · exact absurd h (hnp s hs)
        · exact ⟨z, rfl⟩)
    have hSH : S ⊆ Hbar := fun z ⟨s, hs, h⟩ => closure_half_im' (h ▸ hXh s (hI hs))
    have h0S : (0 : ℂ) ∈ S := ⟨0, h0r, x0⟩
    have hSO : S ⊆ O := pre_sub hS H2.opn ⟨0, h0S, H2.zero⟩ (disjoint_left.2 fun z hz hz' => by
      obtain ⟨s, hs, h⟩ := id hz
      exact H2.rim z hz' (hSH hz) (subset_closure (h ▸ hcov s hs)))
    have hstay := stay H2.opn hS hSO hSH h0S
    obtain ⟨z₁, hz₁⟩ : ∃ z₁, X.path.run r = pt z₁ := by
      rcases h : X.path.run r with _ | z
      · exact absurd h (hnp r hrr)
      · exact ⟨z, rfl⟩
    have hr1 : r < 1 := lt_of_le_of_ne hr.2 fun h => hnp r hrr (by rw [h]; exact x1)
    have hex' := hex.resolve_left hr1.ne
    rcases hstay (show z₁ ∈ S from ⟨r, hrr, hz₁⟩) with h | ⟨x, hx, rfl⟩
    · exact hex' (hz₁ ▸ ⟨z₁, Or.inl h, rfl⟩)
    have hx' := hJ hx
    have hx0 : x ≠ 0 := fun h => by
      have h1 : X.path.run r = X.path.run 0 := by rw [hz₁, h, show X.path.run 0 = pt 0 from x0]; simp
      exact hr.1.ne' (xs (hI hrr) ⟨le_rfl, zero_le_one⟩ h1)
    have hττ : σ < θ r := by rw [← θ0]; exact θm h0r hrr hr.1
    -- the limit of the second path
    have hYr : Y.path.run (ς' r) = mvS T.chart ψ (Wr O') x := by
      have hne : NeBot (𝓝[Ico 0 r] r) := mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ico hr.1.ne]; exact hrr)
      have t1 : Tendsto (fun s => Y.path.run (ς' s)) (𝓝[Ico 0 r] r) (𝓝 (Y.path.run (ς' r))) :=
        (hYc.tendsto _).comp ((c1 r hrr).mono Ico_subset_Icc_self)
      have t2 : Tendsto (fun s => value (X.path.run s)) (𝓝[Ico 0 r] r) (𝓝 (x : ℂ)) := by
        have h1 : ContinuousAt value (pt (x : ℂ)) := N59_2Fin.continuousAt_value
        have h2 : Tendsto X.path.run (𝓝[Ico 0 r] r) (𝓝 (pt (x : ℂ))) := hz₁ ▸ (hXc.tendsto r).mono_left nhdsWithin_le_nhds
        exact h1.tendsto.comp h2
      have t3 : Tendsto (fun s => mvS T.chart ψ (Wr O') (value (X.path.run s))) (𝓝[Ico 0 r] r) (𝓝 (mvS T.chart ψ (Wr O') x)) := by
        refine (C.mvS_cont _ (Or.inr ⟨x, hx', rfl⟩)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨t2, ?_⟩)
        filter_upwards [self_mem_nhdsWithin] with s hs
        obtain ⟨z, hz, h1, -⟩ := hrun s hs
        rw [h1]; exact (hpt z hz).1
      refine tendsto_nhds_unique t1 (t3.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with s hs
      obtain ⟨z, hz, h1, h2⟩ := hrun s hs
      rw [h1, e1 hs, h2]; exact (hpt z hz).2.1.symm
    have hς1 : ς' r ≠ 1 := fun h => by
      have : θ r = 1 := by show ξ (ς' r) = 1; rw [h, hξ.one]
      linarith [heb.2]
    have hp : mvS T.chart ψ (Wr O') x ≠ pole := fun h => hς1 (ys (b1 hrr) ⟨zero_le_one, le_rfl⟩ (by rw [hYr, h]; exact y1.symm))
    obtain ⟨g1, g2⟩ := C.mv_real hx' hp
    set y := (mv T.chart ψ (Wr O') x).re with hy
    have hYy : Y.path.run (ς' r) = realPt y := by rw [hYr, g1]
    have hς0' : 0 < ς' r := by rw [← hs0]; exact m1 h0r hrr hr.1
    have hy0 : y ≠ 0 := fun h => by
      have h1 : Y.path.run (ς' r) = Y.path.run 0 := by rw [hYy, h, show Y.path.run 0 = pt 0 from y0]; simp [realPt]
      exact hς0'.ne' (ys (b1 hrr) ⟨le_rfl, zero_le_one⟩ h1)
    have hpr : ∀ v ∈ Icc (0 : ℝ) 1, ψ (Y.path.run v) = p.run (ξ v) := fun v hv => (hξ.run v hv).symm
    have hyu : y ∉ u.marks := fun h => by
      obtain ⟨v, hv, h1⟩ := hpast y h hy0
      rw [← hYy, hpr _ (b1 hrr)] at h1
      have h2 := hsimple ⟨hv.1, hv.2.trans hσ1.le⟩ ⟨hσ0.trans (θb r hrr).1, (θb r hrr).2⟩ h1
      have h3 : v = θ r := h2
      linarith [hv.2]
    have hxT : x ∉ T.word.marks := hXm r ⟨hr.1, hr1⟩ x hx0 hz₁
    -- the two sides are different
    obtain ⟨a, hxa, hya⟩ : ∃ a : Side, x ∈ a.ray ∧ y ∈ a.opp.ray := by
      by_contra hno
      push Not at hno
      have hl : 0 < x → 0 < y := fun h => by
        have h1 := hno .right (show 0 < (1 : ℝ) * x by linarith)
        have h2 : ¬ 0 < (-1 : ℝ) * y := h1
        exact lt_of_le_of_ne (by linarith) (Ne.symm hy0)
      have hl' : x < 0 → y < 0 := fun h => by
        have h1 := hno .left (show 0 < (-1 : ℝ) * x by linarith)
        have h2 : ¬ 0 < (1 : ℝ) * y := h1
        exact lt_of_le_of_ne (by linarith) hy0
      refine hex' (hz₁ ▸ ⟨x, Or.inr ⟨x, ⟨hx, hp, ⟨hl, fun h => ?_⟩, ⟨hl', fun h => ?_⟩, fun _ => ⟨hxT, hyu⟩⟩, rfl⟩, rfl⟩)
      · by_contra h1; exact absurd (hl' (lt_of_le_of_ne (not_lt.1 h1) hx0)) (not_lt.2 h.le)
      · by_contra h1; exact absurd (hl (lt_of_le_of_ne (not_lt.1 h1) (Ne.symm hx0))) (not_lt.2 h.le)
    obtain ⟨s₁, CX, k1, k2⟩ := run_cut hX hready.1 hXl ⟨hr.1, hr1⟩
    obtain ⟨s₂, CY, l1, l2⟩ := run_cut L.reg L.ord L.life ⟨hς0', lt_of_le_of_ne (b1 hrr).2 hς1⟩
    have hθim : θ '' Icc 0 r = Icc σ (θ r) := by
      apply Subset.antisymm
      · rintro _ ⟨s, hs, rfl⟩; exact ⟨(θb s hs).1, θm.monotoneOn hs hrr hs.2⟩
      · rw [← θ0]; exact intermediate_value_Icc hr.1.le θc
    have hξim : ξ '' Icc 0 (ς' r) = Icc σ (θ r) := by
      rw [hξ.maps le_rfl hς0'.le (b1 hrr).2, hξ.zero]
    refine sign_fail L.side C CX CY (a := p.part 0 (θ r)) (b := p.part σ (θ r)) ?_ ?_ hx' (OnePoint.coe_injective (k1.symm.trans hz₁))
      (OnePoint.coe_injective (l1.symm.trans hYy)) hp rfl hxa hya ?_ ?_
    · rw [trace_part p (hσ0.trans hττ.le), trace_part p hσ0, l2, ← Icc_union_Icc_eq_Icc hσ0 hττ.le, image_union, ← hξim, image_image, image_image]
      congr 1
      exact image_congr fun v hv => (hpr v ⟨hv.1, hv.2.trans (b1 hrr).2⟩).symm
    · rw [trace_part p hττ.le, k2, ← hθim, image_image, image_image]
      exact image_congr fun s hs => (hFp hs).symm
    · intro t ht htp hnt hmem
      rw [l2] at hmem
      obtain ⟨v, hv, h1⟩ := hmem
      obtain ⟨s, hs, rfl⟩ : v ∈ ς' '' Icc 0 r := by
        have := intermediate_value_Icc hr.1.le c1
        rw [hs0] at this; exact this hv
      refine hnt ?_
      rw [k2]
      refine ⟨s, hs, ?_⟩
      rcases hs.2.eq_or_lt with h | h
      · subst h
        rw [hYy] at h1
        have h3 := realPt_inj' h1
        have h4 : (x : ℂ) = t := C.mv_inj_real (Or.inr ⟨x, ⟨hx', hp⟩, rfl⟩) (Or.inr ⟨t, ⟨ht, htp⟩, rfl⟩)
          (Complex.ext h3 (by rw [g2, (C.mv_real ht htp).2]))
        rw [hz₁, h4]; rfl
      · obtain ⟨z, hz, h2, h3⟩ := hrun s ⟨hs.1, h⟩
        rw [e1 ⟨hs.1, h⟩, h3] at h1
        have h5 : mv T.chart ψ (Wr O') z = mv T.chart ψ (Wr O') t := by
          rw [OnePoint.coe_injective h1]
          exact Complex.ext rfl (by simp [(C.mv_real ht htp).2])
        have h4 : z = t := by
          refine C.mv_inj_real ?_ (Or.inr ⟨t, ⟨ht, htp⟩, rfl⟩) h5
          rcases hz with hz | ⟨x', hx', rfl⟩
          · exact Or.inl (i1 hz)
          · exact Or.inr ⟨x', ⟨hJ hx'.1, hx'.2.1⟩, rfl⟩
        rw [h2, h4]; rfl
    · obtain ⟨K, hK, hK1, hK2⟩ := (hsafe (θ r) ⟨hττ.le, hcon⟩).2.2
      refine ⟨K, hK, ?_, hK2⟩
      have := hFp hrr
      have h1 : T.chart (X.path.run r) = p.run (θ r) := this
      rw [hz₁] at h1
      show T.chart (pt (x : ℂ)) ∈ K
      rw [h1]; exact hK1
  -- the prefix
  obtain ⟨rₑ, hrₑ, hre⟩ : e ∈ θ '' Icc 0 r := intermediate_value_Icc hr.1.le θc ⟨by rw [θ0]; exact heb.1, hmain⟩
  have hsub : Icc 0 rₑ ⊆ Icc 0 r := Icc_subset_Icc_right hrₑ.2
  have ha : protectedPortion U f T p σ 1 = upTo F rₑ := by
    have h1 : upTo F rₑ = upTo (fun s => p.run (σ + s)) (e - σ) := by
      refine upTo_clock (φ := fun s => θ s - σ) hrₑ.1 (by simp only [θ0, sub_self]) (by simp only [hre])
        (fun a ha b hb hab => sub_le_sub_right (θm.monotoneOn (hsub ha) (hsub hb) hab) _) ((θc.mono hsub).sub continuousOn_const)
        (hpc.comp (by fun_prop)).continuousOn fun s hs => ?_
      rw [hFp (hsub hs)]; show p.run (θ s) = p.run (σ + (θ s - σ)); rw [add_sub_cancel]
    rw [h1]; rfl
  rw [ha]
  obtain ⟨τ, hτ, q1, q2, q3⟩ := through_spec hFc (onSphere_open T.rangeWindow).isClosed_compl
  have hB : (X.path.map T.chart).through (onSphere T.rangeWindow)ᶜ = upTo F τ := q3
  rw [hB]
  refine (prefix_upTo hτ.1 (hFc.mono (Icc_subset_Icc_right hτ.2))).2 ⟨rₑ, ⟨hrₑ.1, ?_⟩, rfl⟩
  by_contra hlt
  push Not at hlt
  refine q2 (hlt.trans_le (hrₑ.2.trans hr.2)) ?_
  have h1 : τ ∈ Icc 0 r := ⟨hτ.1, hlt.le.trans hrₑ.2⟩
  rw [hFp h1]
  exact (hsafe _ ⟨(θb τ h1).1, hre ▸ θm h1 hrₑ hlt⟩).1

end CriticalFK.P225
