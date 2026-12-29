import CriticalFK.P210Part

/-! P210 (Lemma 6.5): crosscuts off the cells. None ends at the source, and each lies on every
branch whose target separates its ends. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace CriticalFK.P210
open IGBlueprint IGBlueprint.Lib

variable {Ω K : Set Sph} {V g : Sph → ℝ} {x y y' : Sph} {P Q : ℝ → Sph} {s : Side} {a b : ℝ} {D : Set Sph}

/-- An excursion starts after the source and ends before the target. -/
theorem Br.exc_in (hP : Br Ω K V g x y P) (h : Exc Ω P a b) : 0 < a ∧ b < 1 := by
  obtain ⟨t, ht⟩ := exists_between h.lt
  have htI := h.ioo ht
  have hin := h.inside t ht
  have h0 : 0 < t := h.pos.trans_lt ht.1
  have h1 : t < 1 := ht.2.trans_le h.le
  obtain ⟨a', b', D, hD, h2⟩ := hP.ex .left t ⟨h0, h1⟩ hin
  refine ⟨hD.lo.trans_le (not_lt.1 fun hlt => hD.ca (h.inside _ ⟨hlt, h2.1.trans ht.2⟩)), lt_of_le_of_lt (not_lt.1 fun hlt => ?_) hD.hi⟩
  exact hD.cb (h.inside _ ⟨ht.1.trans h2.2, hlt⟩)

theorem Pkt.no_x (hP : Br Ω K V g x y P) (h : Pkt Ω K V g x y P s a b D) : x ∉ closure D := fun hx => by
  rcases h.cl hx with (h1 | h1) | ⟨t, ht, e⟩
  · exact hP.x_off (h.sub h1)
  · exact h1.2.2.1 rfl
  · exact hP.ne_x (h.lo.trans_le ht.1) (ht.2.trans h.hi.le) e

theorem Pkt.cl_sub (h : Pkt Ω K V g x y P s a b D) {S : Set Sph} (hS : S ⊆ D ∪ Bas Ω g x s (P a) (P b)) : closure S ⊆ closure D :=
  closure_minimal (hS.trans (union_subset subset_closure h.base)) isClosed_closure

/-- A connected set off the branch does not come near the source. -/
theorem Br.off_x (hP : Br Ω K V g x y P) {S : Set Sph} (hS : IsPreconnected S) (hn : S.Nonempty) (hs : S ⊆ closure Ω) (hd : ∀ t, P t ∉ S) :
    x ∉ closure S := by
  obtain ⟨s, a, b, D, hD, h⟩ := hP.loc S hS hn hs hd
  exact fun hx => hD.no_x hP (hD.cl_sub h hx)

/-- A connected set off the cells whose closure has boundary points on both sides of the target lies on the branch. -/
theorem Br.on_sep (hP : Br Ω K V g x y P) {S : Set Sph} (hS : IsPreconnected S) (hs : S ⊆ Ω) (hK : Disjoint S K) {w w' : Sph}
    (hw : w ∈ closure S) (hwΩ : w ∉ Ω) (hw' : w' ∈ closure S) (hwΩ' : w' ∉ Ω) (h1 : g w < g y) (h2 : g y < g w') : S ⊆ P '' Icc 0 1 := by
  by_contra hcon
  have hd : ∀ t, P t ∉ S := fun t ht => hcon (hP.on S hS hs hK ⟨t, ht⟩)
  obtain ⟨s, a, b, D, hD, h⟩ := hP.loc S hS (closure_nonempty_iff.1 ⟨w, hw⟩) (hs.trans subset_closure) hd
  have hK' : Disjoint (S ∩ Ω) K := hK.mono_left inter_subset_left
  have key : ∀ v ∈ closure S, v ∉ Ω → s.sign * g v < s.sign * g y := fun v hv hvΩ => by
    rcases hD.touch h hK' hv hvΩ with h3 | h3 | h3
    · exact h3.2.2.2.2.trans hD.sb
    · rw [h3]; exact hD.sab.trans hD.sb
    · rw [h3]; exact hD.sb
  have k1 := key w hw hwΩ
  have k2 := key w' hw' hwΩ'
  cases s <;> simp only [Side.sign] at k1 k2 <;> linarith

/-- An arc between two boundary points which lies on a simple path is one of its excursions. -/
theorem path_exc (hΩ : IsOpen Ω) (hPc : Continuous P) (hPi : InjOn P (Icc 0 1)) (hP0 : P 0 ∉ Ω) (hP1 : P 1 ∉ Ω) (hQ : Continuous Q) (hQi : InjOn Q (Icc 0 1)) {a b : ℝ} (h : Exc Ω Q a b)
    (hs : Q '' Ioo a b ⊆ P '' Icc 0 1) : ∃ v w, Exc Ω P v w ∧ P '' Ioo v w = Q '' Ioo a b ∧ ({P v, P w} : Set Sph) = {Q a, Q b} := by
  obtain ⟨t, ht⟩ := exists_between h.lt
  obtain ⟨u, hu, e⟩ := hs (mem_image_of_mem _ ht)
  obtain ⟨v, w, hvw, huv⟩ := exists_exc hΩ hPc hP0 hP1 hu (e ▸ h.inside t ht)
  have h0 : Q '' Ioo a b ⊆ Ω := by rintro _ ⟨r, hr, rfl⟩; exact h.inside r hr
  have h1 : Q '' Ioo a b ⊆ P '' Ioo v w := hvw.sub hPc hPi (ioo_conn hQ) h0 hs ⟨Q t, mem_image_of_mem _ ht, u, huv, e⟩
  have h2 : Q '' Icc a b ⊆ P '' Icc v w := by
    rw [← ioo_closure hQ h.lt, ← ioo_closure hPc hvw.lt]; exact closure_mono h1
  have hA : Q a ∈ ({P v, P w} : Set Sph) := by
    rw [← hvw.ends hPc, ioo_closure hPc hvw.lt]; exact ⟨h2 ⟨a, ⟨le_rfl, h.lt.le⟩, rfl⟩, h.left⟩
  have hB : Q b ∈ ({P v, P w} : Set Sph) := by
    rw [← hvw.ends hPc, ioo_closure hPc hvw.lt]; exact ⟨h2 ⟨b, ⟨h.lt.le, le_rfl⟩, rfl⟩, h.right⟩
  have hne : Q a ≠ Q b := fun e => h.lt.ne (hQi (h.icc ⟨le_rfl, h.lt.le⟩) (h.icc ⟨h.lt.le, le_rfl⟩) e)
  have hends : P v ∈ Q '' Icc a b ∧ P w ∈ Q '' Icc a b := by
    have ha : Q a ∈ Q '' Icc a b := ⟨a, ⟨le_rfl, h.lt.le⟩, rfl⟩
    have hb : Q b ∈ Q '' Icc a b := ⟨b, ⟨h.lt.le, le_rfl⟩, rfl⟩
    rcases hA with hA | hA <;> rcases hB with hB | hB
    · exact absurd (hA.trans hB.symm) hne
    · exact ⟨hA ▸ ha, hB ▸ hb⟩
    · exact ⟨hB ▸ hb, hA ▸ ha⟩
    · exact absurd (hA.trans hB.symm) hne
  have h3 : P '' Ioo v w = Q '' Ioo a b := by
    refine Subset.antisymm ?_ h1
    obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℝ, ∀ r ∈ Icc a b, φ r ∈ Icc v w ∧ P (φ r) = Q r := by
      choose! φ hφ using fun r (hr : r ∈ Icc a b) => h2 (mem_image_of_mem _ hr)
      exact ⟨φ, hφ⟩
    have hc : IsPreconnected {r ∈ Icc v w | P r ∈ Q '' Icc a b} := by
      have e1 : {r ∈ Icc v w | P r ∈ Q '' Icc a b} = Function.invFunOn P (Icc 0 1) '' (Q '' Icc a b) := by
        ext r
        constructor
        · rintro ⟨hr, hr'⟩
          exact ⟨P r, hr', hPi.leftInvOn_invFunOn (hvw.icc hr)⟩
        · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
          have e2 : Function.invFunOn P (Icc 0 1) (Q q) = φ q := by
            rw [← (hφ q hq).2]; exact hPi.leftInvOn_invFunOn (hvw.icc (hφ q hq).1)
          rw [e2]; exact ⟨(hφ q hq).1, q, hq, (hφ q hq).2.symm⟩
      rw [e1]
      refine (isPreconnected_Icc.image _ hQ.continuousOn).image _ ?_
      have h4 : ContinuousOn (Function.invFunOn P (Icc 0 1)) (P '' Icc 0 1) := by
        refine continuousOn_iff_isClosed.2 fun t ht => ⟨P '' (t ∩ Icc 0 1), ((isCompact_Icc.inter_left ht).image hPc).isClosed, ?_⟩
        ext w
        constructor
        · rintro ⟨h1, v, hv, rfl⟩
          refine ⟨⟨v, ⟨?_, hv⟩, rfl⟩, v, hv, rfl⟩
          rwa [mem_preimage, hPi.leftInvOn_invFunOn hv] at h1
        · rintro ⟨⟨v, ⟨h1, hv⟩, rfl⟩, h2⟩
          exact ⟨by rw [mem_preimage, hPi.leftInvOn_invFunOn hv]; exact h1, h2⟩
      exact h4.mono (h2.trans (image_mono fun r hr => hvw.icc hr))
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨-, q, hq, e3⟩ := hc.ordConnected.out ⟨⟨le_rfl, hvw.lt.le⟩, hends.1⟩ ⟨⟨hvw.lt.le, le_rfl⟩, hends.2⟩ (Ioo_subset_Icc_self hr)
    exact ⟨q, h.inner hq (e3 ▸ hvw.inside r hr), e3⟩
  exact ⟨v, w, hvw, h3, by rw [← hvw.ends hPc, ← h.ends hQ, h3]⟩

theorem Br.same_exc (hP : Br Ω K V g x y P) (hQ : Continuous Q) (hQi : InjOn Q (Icc 0 1)) {a b : ℝ} (h : Exc Ω Q a b)
    (hs : Q '' Ioo a b ⊆ P '' Icc 0 1) : ∃ v w, Exc Ω P v w ∧ P '' Ioo v w = Q '' Ioo a b ∧ ({P v, P w} : Set Sph) = {Q a, Q b} :=
  path_exc hP.opn hP.cont hP.inj (hP.start ▸ hP.x_off) (hP.fin ▸ hP.y_off) hQ hQi h hs

/-- **No crosscut off the cells ends at the source.** -/
theorem Br.exc_x (hP : Br Ω K V g x y P) (hQ : Continuous Q) (hQi : InjOn Q (Icc 0 1)) {a b : ℝ} (h : Exc Ω Q a b) (hK : Disjoint (Q '' Ioo a b) K) :
    Q a ≠ x ∧ Q b ≠ x := by
  have h0 : Q '' Ioo a b ⊆ Ω := by rintro _ ⟨r, hr, rfl⟩; exact h.inside r hr
  by_contra hcon
  have hx : x ∈ ({Q a, Q b} : Set Sph) := by
    by_contra h1
    exact hcon ⟨fun e => h1 (Or.inl e.symm), fun e => h1 (Or.inr e.symm)⟩
  have hs : Q '' Ioo a b ⊆ P '' Icc 0 1 := by
    by_contra h1
    refine hP.off_x (ioo_conn hQ) ((nonempty_Ioo.2 h.lt).image _) (h0.trans subset_closure) (fun t ht => h1 (hP.on _ (ioo_conn hQ) h0 hK ⟨t, ht⟩)) ?_
    rw [← h.ends hQ] at hx; exact hx.1
  obtain ⟨v, w, hvw, -, e⟩ := hP.same_exc hQ hQi h hs
  rw [← e] at hx
  have h2 := hP.exc_in hvw
  rcases hx with e' | e'
  · exact hP.ne_x h2.1 (hvw.lt.le.trans hvw.le) e'.symm
  · exact hP.ne_x (h2.1.trans hvw.lt) hvw.le e'.symm

/-- The targets are dense in the order of the boundary. -/
def Dens (g : Sph → ℝ) (y : ℕ → Sph) : Prop := ∀ α β : ℝ, α < β → ∃ i, g (y i) ∈ Ioo α β

/-- **Each crosscut off the cells is an excursion of a branch of the fan.** -/
theorem on_some {y : ℕ → Sph} {P : ℕ → ℝ → Sph} (hP : ∀ i, Br Ω K V g x (y i) (P i)) (hy : Dens g y) (hQ : Continuous Q) (hQi : InjOn Q (Icc 0 1))
    (hQm : ∀ t, Q t ∈ closure Ω) {a b : ℝ} (h : Exc Ω Q a b) (hK : Disjoint (Q '' Ioo a b) K) :
    ∃ i v w, Exc Ω (P i) v w ∧ P i '' Ioo v w = Q '' Ioo a b ∧ ({P i v, P i w} : Set Sph) = {Q a, Q b} := by
  have h0 : Q '' Ioo a b ⊆ Ω := by rintro _ ⟨r, hr, rfl⟩; exact h.inside r hr
  obtain ⟨hax, hbx⟩ := (hP 0).exc_x hQ hQi h hK
  have hne : Q a ≠ Q b := fun e => h.lt.ne (hQi (h.icc ⟨le_rfl, h.lt.le⟩) (h.icc ⟨h.lt.le, le_rfl⟩) e)
  have hg : g (Q a) ≠ g (Q b) := fun e => hne ((hP 0).ginj _ (hQm a) h.left hax _ (hQm b) h.right hbx e)
  have ha : Q a ∈ closure (Q '' Ioo a b) := by rw [ioo_closure hQ h.lt]; exact ⟨a, ⟨le_rfl, h.lt.le⟩, rfl⟩
  have hb : Q b ∈ closure (Q '' Ioo a b) := by rw [ioo_closure hQ h.lt]; exact ⟨b, ⟨h.lt.le, le_rfl⟩, rfl⟩
  rcases hg.lt_or_gt with hlt | hlt
  · obtain ⟨i, h1, h2⟩ := hy _ _ hlt
    exact ⟨i, (hP i).same_exc hQ hQi h ((hP i).on_sep (ioo_conn hQ) h0 hK ha h.left hb h.right h1 h2)⟩
  · obtain ⟨i, h1, h2⟩ := hy _ _ hlt
    exact ⟨i, (hP i).same_exc hQ hQi h ((hP i).on_sep (ioo_conn hQ) h0 hK hb h.right ha h.left h1 h2)⟩

/-- The two sides of an excursion belong to cells of the two signs. -/
theorem Br.faces (hP : Br Ω K V g x y P) (h : Exc Ω P a b) (s : Side) : ∃ E ⊆ K, E.Nonempty ∧ IsPreconnected E ∧ E ⊆ Ω ∧ (∀ e ∈ E, V e = s.sign * lam 4) ∧
    P '' Icc a b ⊆ closure E := by
  obtain ⟨t, ht⟩ := exists_between h.lt
  obtain ⟨h0, h1⟩ := hP.exc_in h
  obtain ⟨a', b', D, hD, h2⟩ := hP.ex s t ⟨h0.trans ht.1, ht.2.trans h1⟩ (h.inside t ht)
  obtain ⟨E, hE, hEK, hEn, hEc, hEV, hnear⟩ := hD.cell
  refine ⟨E, hEK, hEn, hEc, hE.trans hD.sub, hEV, ?_⟩
  rw [← ioo_closure hP.cont h.lt]
  refine closure_minimal ?_ isClosed_closure
  rintro _ ⟨u, hu, rfl⟩
  have ha' : a' ≤ a := not_lt.1 fun hlt => hD.ca (h.inside _ ⟨hlt, h2.1.trans ht.2⟩)
  have hb' : b ≤ b' := not_lt.1 fun hlt => hD.cb (h.inside _ ⟨ht.1.trans h2.2, hlt⟩)
  have hu' : u ∈ Ioo a' b' := ⟨ha'.trans_lt hu.1, hu.2.trans_le hb'⟩
  obtain ⟨N, hN, h3, h4⟩ := hnear u hu'
  refine mem_closure_iff.2 fun O hO huO => ?_
  obtain ⟨w, hw, hwD⟩ := mem_closure_iff.1 (hD.arc ⟨u, Ioo_subset_Icc_self hu', rfl⟩) _ (hO.inter hN) ⟨huO, h3⟩
  exact ⟨w, hw.1, h4 ⟨hw.2, hwD⟩⟩

end CriticalFK.P210
