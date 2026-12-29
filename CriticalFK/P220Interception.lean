import CriticalFK.P220Separator
import CriticalFK.P220ShortestRoutes
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N15_1

/-! Same-wall interception (L6.10, p. 100): the lower bound in (6.4). -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open IGBlueprint hiding Wall
open scoped Classical
namespace CriticalFK.P220
open S11 S10 P209

variable {S : WallSystem} (γ : ArcLoop S)

/-- The `i`-th piece of the shield is on the wall `M` and meets `C`. -/
def ArcLoop.Meets (M : ℕ) (C : Set Sph) : Prop :=
  ∃ i < γ.N, γ.v i = M ∧ ∃ t ∈ Icc ((i : ℝ) / γ.N) ((i + 1 : ℝ) / γ.N), pt (γ.path t) ∈ C

theorem ArcLoop.on_path {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ i < γ.N, t ∈ Icc ((i : ℝ) / γ.N) ((i + 1 : ℝ) / γ.N) ∧
      pt (γ.path t) ∈ wallTrace S (γ.v i) := by
  obtain ⟨i, hi, hti⟩ := γ.piece ht
  exact ⟨i, hi, hti, γ.on i hi t hti⟩

theorem trace_preconnected (a : Curve) : IsPreconnected a.trace := curveTrace_preconnected' a
where curveTrace_preconnected' (a : Curve) : IsPreconnected a.trace :=
  isPreconnected_Icc.image _ (Lib.N17_2Window.continuous_run a).continuousOn

theorem chain_connected (hS : Planar S) {x : ℂ} {n : ℤ} (hn : n ≠ 0) (hT : Turns γ.path x n) :
    ∀ (r : List WallArc) (e : WallArc),
      (∀ c ∈ e :: r, c.arc.trace ⊆ wallTrace S c.vertex) → ArcChain (e :: r) →
      (∀ c ∈ e :: r, ¬ γ.Meets c.vertex c.arc.trace) →
      (∃ b, (e :: r).getLast? = some b ∧ b.arc.finish = pt x) →
      ∃ C : Set Sph, IsPreconnected C ∧ C ⊆ wallTrace S e.vertex ∧ ¬ γ.Meets e.vertex C ∧
        e.arc.start ∈ C ∧ ∃ w, pt w ∈ C ∧ Turns γ.path w n := by
  intro r
  induction r with
  | nil =>
    intro e htr _ hno ⟨b, hb, hbx⟩
    obtain rfl : e = b := by simpa using hb
    exact ⟨e.arc.trace, trace_preconnected _, htr e (by simp), hno e (by simp),
      curve_start_mem _, x, hbx ▸ curve_finish_mem _, hT⟩
  | cons f r ih =>
    intro e htr hch hno hlast
    obtain ⟨C, hC, hCf, hCn, hsC, w, hw, hTw⟩ := ih f
      (fun c hc => htr c (List.mem_cons_of_mem _ hc)) hch.2
      (fun c hc => hno c (List.mem_cons_of_mem _ hc)) (by simpa using hlast)
    have hef : e.arc.finish = f.arc.start := hch.1
    have hte := htr e (by simp)
    have hfe : f.arc.start ∈ e.arc.trace := hef ▸ curve_finish_mem _
    by_cases hv : e.vertex = f.vertex
    · refine ⟨e.arc.trace ∪ C, (trace_preconnected _).union _ hfe hsC hC,
        union_subset hte (hv ▸ hCf), ?_, Or.inl (curve_start_mem _), w, Or.inr hw, hTw⟩
      rintro ⟨i, hi, hvi, t, ht, hc | hc⟩
      · exact hno e (by simp) ⟨i, hi, hvi, t, ht, hc⟩
      · exact hCn ⟨i, hi, hvi.trans hv, t, ht, hc⟩
    · have hpar : e.vertex % 2 ≠ f.vertex % 2 := fun h =>
        hv (hS.uniq _ _ _ h (hte hfe) (hCf hsC))
      have hoff : ∀ t ∈ Icc (0 : ℝ) 1, pt (γ.path t) ≠ f.arc.start := by
        intro t ht he
        obtain ⟨i, hi, hti, hon⟩ := γ.on_path ht
        rw [he] at hon
        by_cases h1 : γ.v i % 2 = e.vertex % 2
        · exact hno e (by simp) ⟨i, hi, hS.uniq _ _ _ h1 hon (hte hfe), t, hti, he ▸ hfe⟩
        · exact hCn ⟨i, hi, hS.uniq _ _ _ (by omega) hon (hCf hsC), t, hti, he ▸ hsC⟩
      obtain ⟨w', hw', hT'⟩ := γ.transfer hS hCf hC
        (fun i hi hvi t ht hc => hCn ⟨i, hi, hvi, t, ht, hc⟩) hw hn hTw hsC hoff
      exact ⟨e.arc.trace, trace_preconnected _, hte, hno e (by simp), curve_start_mem _,
        w', hw' ▸ hfe, hT'⟩

/-- A route from outside the ball to a point about which the shield turns has a contact
with a shield arc on the same wall. -/
theorem chain_contact (hS : Planar S) {x : ℂ} {n : ℤ} (hn : n ≠ 0) (hT : Turns γ.path x n)
    {c₀ : ℂ} {ρ : ℝ} (hρ : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ.path t - c₀‖ < ρ)
    (e : WallArc) (r : List WallArc)
    (htr : ∀ c ∈ e :: r, c.arc.trace ⊆ wallTrace S c.vertex) (hch : ArcChain (e :: r))
    (hlast : ∃ b, (e :: r).getLast? = some b ∧ b.arc.finish = pt x)
    (hout : e.arc.start ∉ pt '' closedBall c₀ ρ) :
    ∃ c ∈ e :: r, γ.Meets c.vertex c.arc.trace := by
  by_contra hcon
  push Not at hcon
  obtain ⟨C, hC, hCe, hCn, hs, w, hw, hTw⟩ := chain_connected γ hS hn hT r e htr hch hcon hlast
  have hoff : ∀ t ∈ Icc (0 : ℝ) 1, pt (γ.path t) ≠ e.arc.start := fun t ht he =>
    hout (he ▸ ⟨_, by rw [mem_closedBall, dist_eq_norm]; exact (hρ t ht).le, rfl⟩)
  obtain ⟨y, hy, hTy⟩ := γ.transfer hS hCe hC
    (fun i hi hvi t ht hc => hCn ⟨i, hi, hvi, t, ht, hc⟩) hw hn hTw hs hoff
  refine hn (hTy.unique (turns_far γ.cont.continuousOn γ.closed (c := c₀) fun t ht => ?_))
  refine (hρ t ht).trans_le ?_
  by_contra hlt
  exact hout (hy ▸ ⟨y, by rw [mem_closedBall, dist_comm, dist_eq_norm]; exact (not_le.1 hlt).le, rfl⟩)

/-- Cutting the first arc of a route at a time `u`. -/
theorem cut_route {K : Set Sph} {w : WallPoint} {e : WallArc} {r : List WallArc}
    (htr : ∀ c ∈ e :: r, c.arc.trace ⊆ wallTrace S c.vertex) (hch : ArcChain (e :: r))
    (hlast : ∃ b, (e :: r).getLast? = some b ∧ b.vertex = w.1 ∧ b.arc.finish = w.2)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hKe : e.arc.run '' Icc u 1 ⊆ K)
    (hKr : ∀ c ∈ r, c.arc.trace ⊆ K) :
    IsLocalRoute S K (e.vertex, e.arc.run u) w (⟨e.vertex, e.arc.part u 1⟩ :: r) ∧
      routeCost (⟨e.vertex, e.arc.part u 1⟩ :: r) = routeCost (e :: r) := by
  have htp : (e.arc.part u 1).trace = e.arc.run '' Icc u 1 :=
    Lib.N15_1.trace_part e.arc hu.1 hu.2 le_rfl
  have hsub : e.arc.run '' Icc u 1 ⊆ e.arc.trace := image_mono (Icc_subset_Icc hu.1 le_rfl)
  obtain ⟨b, hb, hb1, hb2⟩ := hlast
  constructor
  · refine Or.inr ⟨⟨e.vertex, e.arc.part u 1⟩, if r = [] then ⟨e.vertex, e.arc.part u 1⟩ else b,
      rfl, ?_, rfl, ?_, Lib.N1_1J.part_start _ _ _, ?_, ?_, ?_⟩
    · cases r with
      | nil => simp
      | cons f r => simpa using hb
    · cases r with
      | nil => obtain rfl : e = b := by simpa using hb
               simpa using hb1
      | cons f r => simpa using hb1
    · cases r with
      | nil =>
        obtain rfl : e = b := by simpa using hb
        exact (Lib.N1_1J.part_finish _ _ _).trans (by simpa [Curve.finish] using hb2)
      | cons f r => simpa using hb2
    · intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · exact ⟨htp ▸ hsub.trans (htr e (by simp)), htp ▸ hKe⟩
      · exact ⟨htr c (List.mem_cons_of_mem _ hc), hKr c hc⟩
    · cases r with
      | nil => trivial
      | cons f r => exact ⟨(Lib.N1_1J.part_finish _ _ _).trans hch.1, hch.2⟩
  · cases r <;> rfl

theorem route_step {d : DepthReader} (hd : IsGraphDepth d) (root : ℕ) {e f : WallArc}
    {r : List WallArc} (htr : ∀ c ∈ e :: f :: r, c.arc.trace ⊆ wallTrace S c.vertex)
    (hch : ArcChain (e :: f :: r)) :
    d S root f.vertex + routeCost (f :: r) ≤ d S root e.vertex + routeCost (e :: f :: r) := by
  have h1 : d S root f.vertex ≤
      d S root e.vertex + ((if e.vertex = f.vertex then 0 else 1 : ℕ) : ℕ∞) := by
    split_ifs with hv
    · simp [hv]
    · simpa using graphDepth_contact_le hd S root e.vertex f.vertex
        ⟨e.arc.finish, htr e (by simp) (curve_finish_mem _),
          hch.1 ▸ htr f (by simp) (curve_start_mem _)⟩
  calc d S root f.vertex + routeCost (f :: r)
      ≤ d S root e.vertex + ((if e.vertex = f.vertex then 0 else 1 : ℕ) : ℕ∞) +
          routeCost (f :: r) := by gcongr
    _ = _ := by rw [routeCost, Nat.cast_add, add_assoc]

theorem tail_contact {K : Set Sph} {w : WallPoint} {d : DepthReader} (hd : IsGraphDepth d)
    (root : ℕ) :
    ∀ (r : List WallArc) (e : WallArc),
      (∀ c ∈ e :: r, c.arc.trace ⊆ wallTrace S c.vertex) → ArcChain (e :: r) →
      (∃ b, (e :: r).getLast? = some b ∧ b.vertex = w.1 ∧ b.arc.finish = w.2) →
      (∀ c ∈ r, c.arc.trace ⊆ K) → (∃ c ∈ r, γ.Meets c.vertex c.arc.trace) →
      ∃ i < γ.N, ∃ t ∈ Icc ((i : ℝ) / γ.N) ((i + 1 : ℝ) / γ.N),
        d S root (γ.v i) + localWallDistance S K (γ.v i, pt (γ.path t)) w ≤
          d S root e.vertex + routeCost (e :: r) := by
  intro r
  induction r with
  | nil => rintro e - - - - ⟨c, hc, -⟩; simp at hc
  | cons f r ih =>
    intro e htr hch hlast hK hm
    have htr' : ∀ c ∈ f :: r, c.arc.trace ⊆ wallTrace S c.vertex :=
      fun c hc => htr c (List.mem_cons_of_mem _ hc)
    have hlast' : ∃ b, (f :: r).getLast? = some b ∧ b.vertex = w.1 ∧ b.arc.finish = w.2 := by
      simpa using hlast
    have hstep := route_step hd root htr hch
    by_cases hr : ∃ c ∈ r, γ.Meets c.vertex c.arc.trace
    · obtain ⟨i, hi, t, ht, hle⟩ := ih f htr' hch.2 hlast'
        (fun c hc => hK c (List.mem_cons_of_mem _ hc)) hr
      exact ⟨i, hi, t, ht, hle.trans hstep⟩
    · obtain ⟨c, hc, hmc⟩ := hm
      obtain rfl : c = f := by
        rcases List.mem_cons.1 hc with h | h
        · exact h
        · exact absurd ⟨c, h, hmc⟩ hr
      obtain ⟨i, hi, hvi, t, ht, u, hu, hut⟩ := hmc
      refine ⟨i, hi, t, ht, le_trans ?_ hstep⟩
      obtain ⟨hroute, hcost⟩ := cut_route (K := K) htr' hch.2 hlast' (u := u) hu
        ((image_mono (Icc_subset_Icc hu.1 le_rfl)).trans (hK c (by simp)))
        (fun c hc => hK c (List.mem_cons_of_mem _ hc))
      rw [hvi, ← hut, ← hcost]
      gcongr
      exact iInf_le _ (⟨_, hroute⟩ : {r // IsLocalRoute S K (c.vertex, c.arc.run u) w r})

/-- The last same-wall contact on a first arc which leaves the closed ball. -/
theorem first_contact (hS : Planar S) {x : ℂ} {n : ℤ} (hn : n ≠ 0) (hT : Turns γ.path x n)
    {c₀ : ℂ} {ρ : ℝ} (hρ : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ.path t - c₀‖ < ρ)
    {w : WallPoint} (hwx : w.2 = pt x) {d : DepthReader} (root : ℕ)
    (r : List WallArc) (e : WallArc)
    (htr : ∀ c ∈ e :: r, c.arc.trace ⊆ wallTrace S c.vertex) (hch : ArcChain (e :: r))
    (hlast : ∃ b, (e :: r).getLast? = some b ∧ b.vertex = w.1 ∧ b.arc.finish = w.2)
    (hr : ∀ c ∈ r, c.arc.trace ⊆ pt '' closedBall c₀ ρ)
    (hno : ¬ ∃ c ∈ r, γ.Meets c.vertex c.arc.trace)
    (he : ¬ e.arc.trace ⊆ pt '' closedBall c₀ ρ) :
    ∃ i < γ.N, ∃ t ∈ Icc ((i : ℝ) / γ.N) ((i + 1 : ℝ) / γ.N),
      d S root (γ.v i) + localWallDistance S (pt '' closedBall c₀ ρ) (γ.v i, pt (γ.path t)) w ≤
        d S root e.vertex + routeCost (e :: r) := by
  have hrun := Lib.N17_2Window.continuous_run e.arc
  have hpt : Continuous (pt : ℂ → Sph) := OnePoint.continuous_coe
  let P : ℕ → Set ℝ := fun i => Icc ((i : ℝ) / γ.N) ((i + 1 : ℝ) / γ.N)
  let F : Set ℝ := ⋃ i ∈ {i | i < γ.N ∧ γ.v i = e.vertex},
    Icc (0 : ℝ) 1 ∩ e.arc.run ⁻¹' ((fun t => pt (γ.path t)) '' P i)
  have hF : IsCompact F := by
    refine ((finite_lt_nat γ.N).subset fun i hi => hi.1).isCompact_biUnion fun i _ => ?_
    exact isCompact_Icc.inter_right
      ((isCompact_Icc.image (hpt.comp γ.cont)).isClosed.preimage hrun)
  have hball : ∀ i < γ.N, ∀ t ∈ P i, pt (γ.path t) ∈ pt '' closedBall c₀ ρ := by
    intro i hi t ht
    refine ⟨_, ?_, rfl⟩
    rw [mem_closedBall, dist_eq_norm]
    exact (hρ t ⟨(γ.junction i hi.le).1.trans ht.1,
      ht.2.trans (by simpa using (γ.junction (i + 1) hi).2)⟩).le
  have key : ∀ u₀ ∈ Icc (0 : ℝ) 1, e.arc.run u₀ ∉ pt '' closedBall c₀ ρ →
      ∃ u ∈ F, u₀ < u := by
    intro u₀ hu₀ hout
    have htp : (e.arc.part u₀ 1).trace = e.arc.run '' Icc u₀ 1 :=
      Lib.N15_1.trace_part e.arc hu₀.1 hu₀.2 le_rfl
    obtain ⟨hroute, -⟩ := cut_route (K := univ) htr hch hlast hu₀ (subset_univ _)
      (fun _ _ => subset_univ _)
    rcases hroute with ⟨h, -⟩ | ⟨a, b, ha, hb, -, -, has, hbf, hi, hc⟩
    · simp at h
    obtain ⟨c, hc, i, hi, hvi, t, ht, hmem⟩ := chain_contact γ hS hn hT hρ _ _
      (fun c hc => (hi c hc).1) hc ⟨b, hb, hbf.trans hwx⟩
      (by rw [Lib.N1_1J.part_start]; exact hout)
    rcases List.mem_cons.1 hc with rfl | hc
    · rw [htp] at hmem
      obtain ⟨u, hu, hut⟩ := hmem
      refine ⟨u, mem_biUnion (x := i) ⟨hi, hvi⟩ ⟨⟨hu₀.1.trans hu.1, hu.2⟩, t, ht, hut.symm⟩,
        lt_of_le_of_ne hu.1 ?_⟩
      rintro rfl
      exact hout (hut ▸ hball i hi t ht)
    · exact absurd ⟨c, hc, i, hi, hvi, t, ht, hmem⟩ hno
  obtain ⟨_, ⟨u₀, hu₀, rfl⟩, hout⟩ := not_subset.1 he
  obtain ⟨u₁, hu₁, -⟩ := key u₀ hu₀ hout
  obtain ⟨u, hu, hmax⟩ := hF.exists_isGreatest ⟨u₁, hu₁⟩
  obtain ⟨i, ⟨hi, hvi⟩, hu01, t, ht, hut⟩ := mem_iUnion₂.1 hu
  obtain ⟨hroute, hcost⟩ := cut_route (K := pt '' closedBall c₀ ρ) htr hch hlast hu01 (by
    rintro _ ⟨u', hu', rfl⟩
    by_contra h
    obtain ⟨u'', h1, h2⟩ := key u' ⟨hu01.1.trans hu'.1, hu'.2⟩ h
    exact absurd (hmax h1) (not_le.2 (hu'.1.trans_lt h2))) hr
  refine ⟨i, hi, t, ht, ?_⟩
  have hut' : pt (γ.path t) = e.arc.run u := hut
  rw [hvi, hut', ← hcost]
  gcongr
  exact iInf_le _ (⟨_, hroute⟩ :
    {r // IsLocalRoute S (pt '' closedBall c₀ ρ) (e.vertex, e.arc.run u) w r})

/-- The last same-wall contact of a route which leaves the closed ball. -/
theorem last_contact (hS : Planar S) {x : ℂ} {n : ℤ} (hn : n ≠ 0) (hT : Turns γ.path x n)
    {c₀ : ℂ} {ρ : ℝ} (hρ : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ.path t - c₀‖ < ρ)
    {w : WallPoint} (hwx : w.2 = pt x) {d : DepthReader} (hd : IsGraphDepth d) (root : ℕ) :
    ∀ (r : List WallArc) (e : WallArc),
      (∀ c ∈ e :: r, c.arc.trace ⊆ wallTrace S c.vertex) → ArcChain (e :: r) →
      (∃ b, (e :: r).getLast? = some b ∧ b.vertex = w.1 ∧ b.arc.finish = w.2) →
      (∃ c ∈ e :: r, ¬ c.arc.trace ⊆ pt '' closedBall c₀ ρ) →
      ∃ i < γ.N, ∃ t ∈ Icc ((i : ℝ) / γ.N) ((i + 1 : ℝ) / γ.N),
        d S root (γ.v i) + localWallDistance S (pt '' closedBall c₀ ρ) (γ.v i, pt (γ.path t)) w ≤
          d S root e.vertex + routeCost (e :: r) := by
  intro r
  induction r with
  | nil =>
    rintro e htr hch hlast ⟨c, hc, hout⟩
    obtain rfl : c = e := by simpa using hc
    exact first_contact γ hS hn hT hρ hwx root [] c htr hch hlast (by simp) (by simp) hout
  | cons f r ih =>
    intro e htr hch hlast hout
    by_cases h1 : ∃ c ∈ f :: r, ¬ c.arc.trace ⊆ pt '' closedBall c₀ ρ
    · obtain ⟨i, hi, t, ht, hle⟩ := ih f (fun c hc => htr c (List.mem_cons_of_mem _ hc)) hch.2
        (by simpa using hlast) h1
      exact ⟨i, hi, t, ht, hle.trans (route_step hd root htr hch)⟩
    · have hK : ∀ c ∈ f :: r, c.arc.trace ⊆ pt '' closedBall c₀ ρ := by
        intro c hc
        by_contra h
        exact h1 ⟨c, hc, h⟩
      by_cases h2 : ∃ c ∈ f :: r, γ.Meets c.vertex c.arc.trace
      · exact tail_contact γ hd root _ e htr hch hlast hK h2
      · refine first_contact γ hS hn hT hρ hwx root _ e htr hch hlast hK h2 ?_
        obtain ⟨c, hc, h⟩ := hout
        rcases List.mem_cons.1 hc with rfl | hc
        · exact h
        · exact absurd (hK c hc) h

theorem route_start_mem {U : Set Sph} {x y : WallPoint} {r : List WallArc}
    (h : IsLocalRoute S U x y r) : x.2 ∈ wallTrace S x.1 := by
  rcases h with ⟨-, -, h⟩ | ⟨a, b, ha, -, hav, -, has, -, hi, -⟩
  · exact h.2
  · have := (hi a (List.mem_of_head? ha)).1 (curve_start_mem _)
    rwa [has, hav] at this

theorem route_finish_mem {U : Set Sph} {x y : WallPoint} {r : List WallArc}
    (h : IsLocalRoute S U x y r) : y.2 ∈ wallTrace S y.1 := by
  rcases h with ⟨-, h, h'⟩ | ⟨a, b, -, hb, -, hbv, -, hbf, hi, -⟩
  · exact h ▸ h'.2
  · have := (hi b (List.mem_of_getLast? hb)).1 (curve_finish_mem _)
    rwa [hbf, hbv] at this

/-- Interception (L6.10, p. 100) on the same wall: a shield which turns about `x` inside the
ball bounds the depth of a wall through `x` from below. -/
theorem interception (hS : Planar S) {x : ℂ} {n : ℤ} (hn : n ≠ 0) (hT : Turns γ.path x n)
    {c₀ : ℂ} {ρ : ℝ} (hρ : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ.path t - c₀‖ < ρ)
    {w : WallPoint} (hwx : w.2 = pt x) (hw : w.2 ∈ wallTrace S w.1)
    {d : DepthReader} (hd : IsGraphDepth d) (root : ℕ)
    (hroot : ¬ wallTrace S root ⊆ pt '' closedBall c₀ ρ) (hfin : d S root w.1 < ⊤) :
    ∃ i < γ.N, ∃ t ∈ Icc ((i : ℝ) / γ.N) ((i + 1 : ℝ) / γ.N),
      d S root (γ.v i) + localWallDistance S (pt '' closedBall c₀ ρ) (γ.v i, pt (γ.path t)) w ≤
        d S root w.1 := by
  obtain ⟨z, hz, hzo⟩ := not_subset.1 hroot
  have hle : localWallDistance S univ (root, z) w ≤ d S root w.1 := by
    obtain ⟨a, b, r, hr, hc⟩ := graphDepth_attained hd S root w.1 hfin
    have ha : a ∈ wallTrace S root := route_start_mem hr
    have hb : b ∈ wallTrace S w.1 := route_finish_mem hr
    calc localWallDistance S univ (root, z) w
        ≤ localWallDistance S univ (root, z) (root, a) +
            localWallDistance S univ (root, a) w := localWallDistance_triangle ..
      _ ≤ localWallDistance S univ (root, z) (root, a) +
            (localWallDistance S univ (root, a) (w.1, b) +
              localWallDistance S univ (w.1, b) w) := by
            gcongr; exact localWallDistance_triangle ..
      _ ≤ 0 + (d S root w.1 + 0) := by
            gcongr
            · exact (fullWallDistance_zero S root z a hz ha).le
            · exact (iInf_le _ (⟨r, hr⟩ : {r // IsLocalRoute S univ (root, a) (w.1, b) r})).trans
                hc.le
            · exact (fullWallDistance_zero S w.1 b w.2 hb hw).le
      _ = _ := by simp
  obtain ⟨r, hr, hc⟩ := localWallDistance_attained S univ _ _ (hle.trans_lt hfin)
  rcases hr with ⟨rfl, h, -⟩ | ⟨a, b, ha, hb, hav, hbv, has, hbf, hi, hch⟩
  · -- the root passes through the point itself, which lies in the ball
    refine absurd ?_ hzo
    have hzx : z = pt x := (congrArg Prod.snd h).trans hwx
    rw [hzx]
    by_contra hx
    refine hn (hT.unique (turns_far γ.cont.continuousOn γ.closed (c := c₀) fun t ht => ?_))
    refine (hρ t ht).trans_le ?_
    by_contra hlt
    exact hx ⟨x, by rw [mem_closedBall, dist_comm, dist_eq_norm]; exact (not_le.1 hlt).le, rfl⟩
  · obtain ⟨r, rfl⟩ : ∃ r', r = a :: r' := by
      cases r with
      | nil => simp at ha
      | cons f r => exact ⟨r, by simpa using ha⟩
    obtain ⟨i, hi', t, ht, h⟩ := last_contact γ hS hn hT hρ hwx hd root r a
      (fun c hc => (hi c hc).1) hch ⟨b, hb, hbv, hbf⟩
      ⟨a, by simp, fun h => hzo (h (by have := curve_start_mem a.arc; rwa [has] at this))⟩
    refine ⟨i, hi', t, ht, h.trans ?_⟩
    rw [hav, graphDepth_self_zero hd S root ⟨z, hz⟩, zero_add, hc]
    exact hle

end CriticalFK.P220
