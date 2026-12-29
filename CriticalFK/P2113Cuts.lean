import CriticalFK.P2113Apart

/-! P2113: ties at one cut, one surface. If the minimum of a side over the time before a cut is its value at the cut, then the cut is just after a designated jump; if the minimum over the time after a cut is its value there, the cut is
just before a designated jump; the minima before and after a cut are never equal, unless one of the two times is a point. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2113
open I01 S08 P965 P1645 P1153 P1374 P1513 P1644 P143

section path
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {a : S12.Address} {v : S12.PrimaryNode}

theorem mn_self (f : ℕ → ℕ) (s : Fin 2) (j : ℕ) : mn p ω a f f s j = len p ω a j (f j) s := by
  unfold mn
  have : {k | ∃ i, f j ≤ i ∧ i ≤ f j ∧ k = len p ω a j i s} = {len p ω a j (f j) s} := by
    ext k
    simp only [mem_ofPred_eq, mem_singleton_iff]
    exact ⟨fun ⟨i, h1, h2, h3⟩ => by rw [h3, le_antisymm h2 h1], fun h => ⟨f j, le_rfl, le_rfl, h⟩⟩
  rw [this, csInf_singleton]

/-- The value of a side at a cut. -/
theorem cut_val (g : Base p ω) (hv : (p.limit ω).tree a = .inr v) (hF : Fine (side (path v), life v)) {f : ℕ → ℕ} {θ : ℝ≥0} (C : Cut p ω a v f θ) (s : Fin 2) {m : ℝ}
    (hm : Tendsto (fun j => (mn p ω a f f s j : ℝ) / p.scale j) atTop (𝓝 m)) :
    (G (path v) θ = 0 → m = sw v s θ) ∧ ∀ I, G (path v) θ ≠ 0 → At p ω a v I θ → ((∀ᶠ j in atTop, f j = I j) ∧ m = Function.leftLim (sw v s) θ) ∨ ((∀ᶠ j in atTop, f j = I j + 1) ∧ m = sw v s θ) := by
  have W : Win p ω a v f f θ θ := ⟨C, C, .of_forall fun _ => le_rfl⟩
  set U := Ultrafilter.of (atTop : Filter ℕ)
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨θ', h, p1, p2, p3, p4, p5, -⟩ := P1644.seen g hv hF W s hU (i := f) (.of_forall fun _ => le_rfl) (.of_forall fun _ => le_rfl)
  obtain rfl := le_antisymm p2 p1
  obtain rfl : h = m := tendsto_nhds_unique (p5.congr fun j => by rw [mn_self]) (hm.mono_left hU)
  refine ⟨p4.flat, fun I h0 hI => ?_⟩
  rcases C.at_jump g hv h0 hI with c | c <;> rcases p4.jump h0 I hI with d | d
  · exact .inl ⟨c, d.2⟩
  · obtain ⟨j, r1, r2⟩ := ((c.filter_mono hU).and d.1).exists; omega
  · obtain ⟨j, r1, r2⟩ := ((c.filter_mono hU).and d.1).exists; omega
  · exact .inr ⟨c, d.2⟩

theorem back_cut (g : Base p ω) (hv : (p.limit ω).tree a = .inr v) (hF : Fine (side (path v), life v)) {f f' : ℕ → ℕ} {x θ : ℝ≥0} (W : Win p ω a v f f' x θ) (hlt : ∀ᶠ j in atTop, f j < f' j) (s : Fin 2) {m : ℝ}
    (hm : Tendsto (fun j => (mn p ω a f f' s j : ℝ) / p.scale j) atTop (𝓝 m)) (hm' : Tendsto (fun j => (mn p ω a f' f' s j : ℝ) / p.scale j) atTop (𝓝 m)) :
    G (path v) θ ≠ 0 ∧ ∀ I, At p ω a v I θ → ∀ᶠ j in atTop, f' j = I j + 1 := by
  obtain ⟨s', hne, hs⟩ := other s
  obtain ⟨v0, v1⟩ := cut_val g hv hF W.last s hm'
  have hx : x ≤ θ := NNReal.coe_le_coe.1 (le_of_tendsto_of_tendsto (W.first.fin.tendsto g hv) (W.last.fin.tendsto g hv) (by
    filter_upwards [hlt, (T_atTop g.scale).eventually_gt_atTop 0] with j r1 r2 using div_le_div_of_nonneg_right (by exact_mod_cast r1.le) r2.le))
  have back : x < θ → BackAt (sw v s) θ m := fun h => ⟨x, h, fun r hr => above g hv hF W s hm hr.1 hr.2⟩
  have h0 : G (path v) θ ≠ 0 := fun h0 => by
    rcases hx.eq_or_lt with rfl | hx
    · obtain ⟨j, hj⟩ := hlt.exists
      exact absurd (W.first.same_flat W.last h0 j) hj.ne
    · exact W.last.no_loc h0 (pos_of_gt hx) s ⟨m, .inl (v0 h0).symm, .inl (back hx)⟩
  refine ⟨h0, fun I hI => ?_⟩
  rcases v1 I h0 hI with c | c
  · exfalso
    rcases hx.eq_or_lt with rfl | hx
    · rcases W.first.at_jump g hv h0 hI with d | d <;> obtain ⟨j, r1, r2, r3⟩ := (hlt.and (c.1.and d)).exists <;> omega
    · exact no_back hF hne hs W.last.lt h0 (c.2 ▸ back hx)
  · exact c.1

theorem fwd_cut (g : Base p ω) (hv : (p.limit ω).tree a = .inr v) (hF : Fine (side (path v), life v)) {f f' : ℕ → ℕ} {θ y : ℝ≥0} (W : Win p ω a v f f' θ y) (hlt : ∀ᶠ j in atTop, f j < f' j) (s : Fin 2) {m : ℝ}
    (hm : Tendsto (fun j => (mn p ω a f f' s j : ℝ) / p.scale j) atTop (𝓝 m)) (hm' : Tendsto (fun j => (mn p ω a f f s j : ℝ) / p.scale j) atTop (𝓝 m)) :
    G (path v) θ ≠ 0 ∧ ∀ I, At p ω a v I θ → ∀ᶠ j in atTop, f j = I j := by
  obtain ⟨s', hne, hs⟩ := other s
  obtain ⟨v0, v1⟩ := cut_val g hv hF W.first s hm'
  have hx : θ ≤ y := NNReal.coe_le_coe.1 (le_of_tendsto_of_tendsto (W.first.fin.tendsto g hv) (W.last.fin.tendsto g hv) (by
    filter_upwards [hlt, (T_atTop g.scale).eventually_gt_atTop 0] with j r1 r2 using div_le_div_of_nonneg_right (by exact_mod_cast r1.le) r2.le))
  have fwd : θ < y → FwdAt (sw v s) θ m := fun h => ⟨y, h, fun r hr => above g hv hF W s hm hr.1 hr.2⟩
  have h0 : G (path v) θ ≠ 0 := fun h0 => by
    rcases hx.eq_or_lt with rfl | hx
    · obtain ⟨j, hj⟩ := hlt.exists
      exact absurd (W.first.same_flat W.last h0 j) hj.ne
    · rcases eq_or_lt_of_le (zero_le (a := θ)) with rfl | hp
      · exact hF 0 0 0 W.first.lt ⟨s, s', hne, .inr (.inr (.inr (.inr (.inl (by have := fwd hx; rw [v0 h0] at this; exact this)))))⟩
      · exact W.first.no_loc h0 hp s ⟨m, .inl (v0 h0).symm, .inr (fwd hx)⟩
  refine ⟨h0, fun I hI => ?_⟩
  rcases v1 I h0 hI with c | c
  · exact c.1
  · exfalso
    rcases hx.eq_or_lt with rfl | hx
    · rcases W.last.at_jump g hv h0 hI with d | d <;> obtain ⟨j, r1, r2, r3⟩ := (hlt.and (c.1.and d)).exists <;> omega
    · exact no_fwd hF hne hs W.first.lt h0 (c.2 ▸ fwd hx)

theorem mid_cut (g : Base p ω) (hv : (p.limit ω).tree a = .inr v) (hF : Fine (side (path v), life v)) {f₀ f f₁ : ℕ → ℕ} {x θ y : ℝ≥0} (W₁ : Win p ω a v f₀ f x θ) (W₂ : Win p ω a v f f₁ θ y)
    (h1 : ∀ᶠ j in atTop, f₀ j < f j) (h2 : ∀ᶠ j in atTop, f j < f₁ j) (s : Fin 2) {m : ℝ} (hm₁ : Tendsto (fun j => (mn p ω a f₀ f s j : ℝ) / p.scale j) atTop (𝓝 m))
    (hm₂ : Tendsto (fun j => (mn p ω a f f₁ s j : ℝ) / p.scale j) atTop (𝓝 m)) : False := by
  obtain ⟨s', hne, hs⟩ := other s
  set U := Ultrafilter.of (atTop : Filter ℕ)
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨i₁, hi₁⟩ := mn_arg (p := p) (ω := ω) (a := a) f₀ f s
  obtain ⟨i₂, hi₂⟩ := mn_arg (p := p) (ω := ω) (a := a) f f₁ s
  have a₁ : ∀ᶠ j in U, f₀ j ≤ i₁ j ∧ i₁ j ≤ f j ∧ mn p ω a f₀ f s j = len p ω a j (i₁ j) s := hU (W₁.le.mono hi₁)
  have a₂ : ∀ᶠ j in U, f j ≤ i₂ j ∧ i₂ j ≤ f₁ j ∧ mn p ω a f f₁ s j = len p ω a j (i₂ j) s := hU (W₂.le.mono hi₂)
  obtain ⟨θ₁, h₁, p1, p2, p3, p4, p5, -⟩ := P1644.seen g hv hF W₁ s hU (a₁.mono fun j h => h.1) (a₁.mono fun j h => h.2.1)
  obtain ⟨θ₂, h₂, q1, q2, q3, q4, q5, -⟩ := P1644.seen g hv hF W₂ s hU (a₂.mono fun j h => h.1) (a₂.mono fun j h => h.2.1)
  obtain rfl : h₁ = m := tendsto_nhds_unique (p5.congr' (a₁.mono fun j h => by simp only [h.2.2])) (hm₁.mono_left hU)
  obtain rfl : h₂ = h₁ := tendsto_nhds_unique (q5.congr' (a₂.mono fun j h => by simp only [h.2.2])) (hm₂.mono_left hU)
  have hθ : θ₁ = θ₂ := by
    rcases (p2.trans q1).lt_or_eq with h | h
    · rcases special g hv hF W₁ hs hm₁ p1 p2 p3 (p4.val g hv p3) with w | w
      · exact (hF θ₁ θ₂ h₂ q3 ⟨s, s', hne, .inr (.inr (.inr (.inr (.inr ⟨h, w, q4.val g hv q3⟩))))⟩).elim
      · exact (w θ₂ q3 h.ne' (q4.val g hv q3)).elim
    · exact h
  subst hθ
  obtain rfl : θ = θ₁ := le_antisymm q1 p2
  have W₀ : Win p ω a v f f θ θ := ⟨W₂.first, W₂.first, .of_forall fun _ => le_rfl⟩
  obtain ⟨m', -, hm'⟩ := mn_limit g hv hF W₀ s
  obtain ⟨v0, v1⟩ := cut_val g hv hF W₂.first s hm'
  by_cases h0 : G (path v) θ = 0
  · obtain rfl : m' = h₂ := (v0 h0).trans (p4.flat h0).symm
    exact (back_cut g hv hF W₁ h1 s hm₁ hm').1 h0
  · obtain ⟨I, hI⟩ := P1644.jump_at g hv p3 h0
    rcases v1 I h0 hI with c | c
    · rcases p4.jump h0 I hI with d | d
      · obtain rfl : m' = h₂ := c.2.trans d.2.symm
        obtain ⟨j, r1, r2⟩ := (c.1.and ((back_cut g hv hF W₁ h1 s hm₁ hm').2 I hI)).exists; omega
      · obtain ⟨j, r1, r2, r3⟩ := (d.1.and (a₁.and (hU c.1))).exists; omega
    · rcases q4.jump h0 I hI with d | d
      · obtain ⟨j, r1, r2, r3⟩ := (d.1.and (a₂.and (hU c.1))).exists; omega
      · obtain rfl : m' = h₂ := c.2.trans d.2.symm
        obtain ⟨j, r1, r2⟩ := (c.1.and ((fwd_cut g hv hF W₂ h2 s hm₂ hm').2 I hI)).exists; omega
end path

section run
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {z : Ω × MosaicMarks} {h : ℕ}

/-- The times of an admissible list are legal. -/
theorem valid_cut (S : Pt p z h) {n t} (ht : IsCut h n t) : ∀ᶠ j in atTop, ValidTime (p.finite j z.1) (p.scale j) (mosaicRequests h) z.2 n t := by
  have hp : ∀ {i r}, (mosaicRequests h)[i]? = some r → ∀ᶠ j in atTop, (readMosaicPiece (p.finite j z.1) (p.scale j) (mosaicRequests h) z.2 i r).Valid (p.scale j) (mosaicRequests h) z.2 :=
    fun hr => S.site.adm.mono fun j hj => hj.2.1 _ (P1311.piece_mem hr)
  cases ht with
  | start => exact .of_forall fun j => ⟨trivial, by simp, fun i hi => by simp at hi⟩
  | sweep_first hr => obtain ⟨i, hi⟩ := List.getElem?_of_mem hr; exact (hp hi).mono fun j hj => hj.2.2.2.1
  | sweep_last hr => obtain ⟨i, hi⟩ := List.getElem?_of_mem hr; exact (hp hi).mono fun j hj => hj.2.2.2.2.1
  | stop hr => obtain ⟨i, hi⟩ := List.getElem?_of_mem hr; exact (hp hi).mono fun j hj => hj.2.2.2.1
  | @before i r hr ha hj =>
    refine S.site.adm.mono fun j hA => ⟨trivial, by simp, fun i' hi' => ?_⟩
    obtain rfl : i = i' := by simpa using hi'
    subst ha; exact des (S := (run p z h).stage j) hA hr hj
  | @after i r hr ha hj =>
    refine S.site.adm.mono fun j hA => ⟨trivial, by simp, fun i' hi' => ?_⟩
    obtain rfl : i = i' := by simpa using hi'
    subst ha; exact des (S := (run p z h).stage j) hA hr hj

theorem next_time {f f' : ℕ → ℕ} {a v} {x y : ℝ≥0} (g : Base p z.1) (hv : (p.limit z.1).tree a = .inr v) (C : Cut p z.1 a v f x) (C' : Cut p z.1 a v f' y) (h : ∀ᶠ j in atTop, f' j = f j + 1) : x = y := by
  have r4 := (C.fin.tendsto g hv).add ((tendsto_const_nhds (x := (1:ℝ))).div_atTop (T_atTop g.scale))
  rw [add_zero] at r4
  exact NNReal.coe_injective (tendsto_nhds_unique (r4.congr' (h.mono fun j hj => by simp only [hj, Nat.cast_add, Nat.cast_one, add_div])) (C'.fin.tendsto g hv))

/-- **A cut at the time of a jump** is just before or just after a designated jump. -/
theorem named_jump (S : Pt p z h) {n a v t} (hv : (p.limit z.1).tree a = .inr v) (hf : P873.Follows p z.1 n a) (hn : Here p z.1 n) (ht : IsCut h n t) {f x} (C : Cut p z.1 a v f x)
    (e : ∀ᶠ j in atTop, Stp ((run p z h).stage j) n t = f j ∧ f j ≤ (mosaicTrace (p.finite j z.1) n).length) (h0 : G (path v) x ≠ 0) {I : ℕ → ℕ} (hI : At p z.1 a v I x) :
    ∃ i r, (mosaicRequests h)[i]? = some r ∧ r.address = n ∧ r.isJump = true ∧ ((t = .beforeJump i ∧ ∀ᶠ j in atTop, f j = I j) ∨ (t = .afterJump i ∧ ∀ᶠ j in atTop, f j = I j + 1)) := by
  have g := S.site.ready.base
  have hV := valid_cut S ht
  have tx := C.fin.tendsto g hv
  have key : ∀ i, (t = .beforeJump i ∨ t = .afterJump i) → ∃ r, (mosaicRequests h)[i]? = some r ∧ r.address = n ∧ r.isJump = true := fun i hi => by
    obtain ⟨j, hj⟩ := hV.exists
    exact designated_request (hj.2.2 i hi)
  cases t with
  | start =>
    exfalso
    have : (x : ℝ) = 0 := tendsto_nhds_unique tx (tendsto_const_nhds.congr' (e.mono fun j hj => by
      have : f j = 0 := hj.1.symm
      simp [this]))
    rw [NNReal.coe_eq_zero.1 this] at h0
    exact h0 (G_zero _)
  | stop => obtain ⟨j, hj⟩ := hV.exists; exact absurd rfl hj.2.1
  | mark lo hi k =>
    exfalso
    obtain ⟨j, hj⟩ := hV.exists
    obtain ⟨b1, b2, b3, -⟩ := hj.1
    have h6 := floor_time g (mosaicTime z.2 (.mark lo hi k)).toNNReal
    rw [Real.coe_toNNReal _ (b1.trans b3.le)] at h6
    have : (x : ℝ) = mosaicTime z.2 (.mark lo hi k) := tendsto_nhds_unique tx (h6.congr' (e.mono fun j hj => by
      have : f j = ⌊T p j * mosaicTime z.2 (.mark lo hi k)⌋₊ := hj.1.symm
      simp only [this]))
    have hq := (S.site.ready.quiet lo hi k b2 a v hv).1
    rw [← this, Real.toNNReal_coe] at hq
    exact h0 hq
  | beforeJump i =>
    obtain ⟨r, h1, h2, h3⟩ := key i (.inl rfl)
    refine ⟨i, r, h1, h2, h3, .inl ⟨rfl, (C.at_jump g hv h0 hI).resolve_right fun c => ?_⟩⟩
    obtain ⟨f', y, C', e'⟩ := cut_seq S hv hf hn (.after h1 h2 h3)
    have hn : ∀ᶠ j in atTop, f' j = f j + 1 := by
      filter_upwards [e, e', S.site.adm] with j a b hA
      subst h2
      rw [← a.1, ← b.1]; exact after_eq (h := h) (des (S := (run p z h).stage j) hA h1 h3)
    obtain rfl := next_time g hv C C' hn
    rcases C'.at_jump g hv h0 hI with d | d <;> obtain ⟨j, r1, r2, r3⟩ := (hn.and (c.and d)).exists <;> omega
  | afterJump i =>
    obtain ⟨r, h1, h2, h3⟩ := key i (.inr rfl)
    refine ⟨i, r, h1, h2, h3, .inr ⟨rfl, (C.at_jump g hv h0 hI).resolve_left fun c => ?_⟩⟩
    obtain ⟨f', y, C', e'⟩ := cut_seq S hv hf hn (.before h1 h2 h3)
    have hn : ∀ᶠ j in atTop, f j = f' j + 1 := by
      filter_upwards [e, e', S.site.adm] with j a b hA
      subst h2
      rw [← a.1, ← b.1]; exact after_eq (h := h) (des (S := (run p z h).stage j) hA h1 h3)
    obtain rfl := next_time g hv C' C hn
    rcases C'.at_jump g hv h0 hI with d | d <;> obtain ⟨j, r1, r2, r3⟩ := (hn.and (c.and d)).exists <;> omega

/-- At a jump which is seen in the limit, the value of one of the two sides changes. -/
theorem moved (S : Pt p z h) {n a v} (hv : (p.limit z.1).tree a = .inr v) (hf : P873.Follows p z.1 n a) (hn : Here p z.1 n) {i r} (h1 : (mosaicRequests h)[i]? = some r) (h2 : r.address = n) (h3 : r.isJump = true)
    {f f' x y} (C : Cut p z.1 a v f x) (C' : Cut p z.1 a v f' y) (e : ∀ᶠ j in atTop, Stp ((run p z h).stage j) n (.beforeJump i) = f j ∧ f j ≤ (mosaicTrace (p.finite j z.1) n).length)
    (e' : ∀ᶠ j in atTop, Stp ((run p z h).stage j) n (.afterJump i) = f' j ∧ f' j ≤ (mosaicTrace (p.finite j z.1) n).length) (h0 : G (path v) x ≠ 0 ∨ G (path v) y ≠ 0) :
    ¬ ∀ s, ∀ᶠ j in atTop, (run p z h).low n (.beforeJump i) (.beforeJump i) s j = (run p z h).low n (.afterJump i) (.afterJump i) s j := by
  intro H
  have g := S.site.ready.base
  have F := S.set3.fine a v hv
  have hs : ∀ᶠ j in atTop, f' j = f j + 1 := by
    filter_upwards [e, e', S.site.adm] with j a b hA
    subst h2
    rw [← a.1, ← b.1]; exact after_eq (h := h) (des (S := (run p z h).stage j) hA h1 h3)
  obtain rfl := next_time g hv C C' hs
  have h0 := h0.elim id id
  obtain ⟨I, hI⟩ := P1644.jump_at g hv C.lt h0
  obtain ⟨b, hb⟩ := P1644.jump_some h0
  obtain ⟨s, rfl⟩ : ∃ s, num s = b := by
    fin_cases b
    · exact ⟨.left, rfl⟩
    · exact ⟨.right, rfl⟩
  obtain ⟨m, -, l1⟩ := mn_limit g hv F ⟨C, C, .of_forall fun _ => le_rfl⟩ (num s)
  have l2 : Tendsto (fun j => (mn p z.1 a f' f' (num s) j : ℝ) / p.scale j) atTop (𝓝 m) := l1.congr' (by
    filter_upwards [H s, low_seq hn hf e e s, low_seq hn hf e' e' s] with j r1 r2 r3
    rw [r2, r3] at r1
    rw [show mn p z.1 a f f (num s) j = mn p z.1 a f' f' (num s) j by exact_mod_cast r1])
  rcases (cut_val g hv F C (num s) l1).2 I h0 hI with c | c <;> rcases (cut_val g hv F C' (num s) l2).2 I h0 hI with d | d
  · obtain ⟨j, r1, r2, r3⟩ := (hs.and (c.1.and d.1)).exists; omega
  · exact hb (c.2.symm.trans d.2)
  · obtain ⟨j, r1, r2, r3⟩ := (hs.and (c.1.and d.1)).exists; omega
  · obtain ⟨j, r1, r2, r3⟩ := (hs.and (c.1.and d.1)).exists; omega

/-- The minimum before a cut is the value there: a cut just after a designated jump. -/
theorem tie_after (S : Pt p z h) {n t u} (hn : Here p z.1 n) (ht : IsCut h n t) (hu : IsCut h n u) (s : F14.Side) (hlt : ∀ᶠ j in atTop, Stp ((run p z h).stage j) n t < Stp ((run p z h).stage j) n u)
    (he : ∀ᶠ j in atTop, (run p z h).low n t u s j = (run p z h).low n u u s j) : ∃ i r, (mosaicRequests h)[i]? = some r ∧ r.address = n ∧ r.isJump = true ∧ u = .afterJump i ∧
      ¬ ∀ s, ∀ᶠ j in atTop, (run p z h).low n (.beforeJump i) (.beforeJump i) s j = (run p z h).low n (.afterJump i) (.afterJump i) s j := by
  have g := S.site.ready.base
  obtain ⟨a, v, hv, hf⟩ := follow g n hn
  obtain ⟨f, x, C, e⟩ := cut_seq S hv hf hn ht
  obtain ⟨f', y, C', e'⟩ := cut_seq S hv hf hn hu
  have F := S.set3.fine a v hv
  have hlt' : ∀ᶠ j in atTop, f j < f' j := by filter_upwards [hlt, e, e'] with j a b c; rwa [b.1, c.1] at a
  have W : Win p z.1 a v f f' x y := ⟨C, C', hlt'.mono fun _ h => h.le⟩
  obtain ⟨m, -, l1⟩ := mn_limit g hv F W (num s)
  have l2 : Tendsto (fun j => (mn p z.1 a f' f' (num s) j : ℝ) / p.scale j) atTop (𝓝 m) := l1.congr' (by
    filter_upwards [he, low_seq hn hf e e' s, low_seq hn hf e' e' s] with j r1 r2 r3
    rw [r2, r3] at r1
    rw [show mn p z.1 a f f' (num s) j = mn p z.1 a f' f' (num s) j by exact_mod_cast r1])
  obtain ⟨h0, k⟩ := back_cut g hv F W hlt' (num s) l1 l2
  obtain ⟨I, hI⟩ := P1644.jump_at g hv C'.lt h0
  obtain ⟨i, r, h1, h2, h3, ⟨-, c⟩ | ⟨c, -⟩⟩ := named_jump S hv hf hn hu C' e' h0 hI
  · obtain ⟨j, r1, r2⟩ := (c.and (k I hI)).exists; omega
  · subst c
    obtain ⟨f₀, x₀, C₀, e₀⟩ := cut_seq S hv hf hn (.before h1 h2 h3)
    exact ⟨i, r, h1, h2, h3, rfl, moved S hv hf hn h1 h2 h3 C₀ C' e₀ e' (.inr h0)⟩

theorem tie_before (S : Pt p z h) {n t u} (hn : Here p z.1 n) (ht : IsCut h n t) (hu : IsCut h n u) (s : F14.Side) (hlt : ∀ᶠ j in atTop, Stp ((run p z h).stage j) n t < Stp ((run p z h).stage j) n u)
    (he : ∀ᶠ j in atTop, (run p z h).low n t u s j = (run p z h).low n t t s j) : ∃ i r, (mosaicRequests h)[i]? = some r ∧ r.address = n ∧ r.isJump = true ∧ t = .beforeJump i ∧
      ¬ ∀ s, ∀ᶠ j in atTop, (run p z h).low n (.beforeJump i) (.beforeJump i) s j = (run p z h).low n (.afterJump i) (.afterJump i) s j := by
  have g := S.site.ready.base
  obtain ⟨a, v, hv, hf⟩ := follow g n hn
  obtain ⟨f, x, C, e⟩ := cut_seq S hv hf hn ht
  obtain ⟨f', y, C', e'⟩ := cut_seq S hv hf hn hu
  have F := S.set3.fine a v hv
  have hlt' : ∀ᶠ j in atTop, f j < f' j := by filter_upwards [hlt, e, e'] with j a b c; rwa [b.1, c.1] at a
  have W : Win p z.1 a v f f' x y := ⟨C, C', hlt'.mono fun _ h => h.le⟩
  obtain ⟨m, -, l1⟩ := mn_limit g hv F W (num s)
  have l2 : Tendsto (fun j => (mn p z.1 a f f (num s) j : ℝ) / p.scale j) atTop (𝓝 m) := l1.congr' (by
    filter_upwards [he, low_seq hn hf e e' s, low_seq hn hf e e s] with j r1 r2 r3
    rw [r2, r3] at r1
    rw [show mn p z.1 a f f' (num s) j = mn p z.1 a f f (num s) j by exact_mod_cast r1])
  obtain ⟨h0, k⟩ := fwd_cut g hv F W hlt' (num s) l1 l2
  obtain ⟨I, hI⟩ := P1644.jump_at g hv C.lt h0
  obtain ⟨i, r, h1, h2, h3, ⟨c, -⟩ | ⟨-, c⟩⟩ := named_jump S hv hf hn ht C e h0 hI
  · subst c
    obtain ⟨f₀, x₀, C₀, e₀⟩ := cut_seq S hv hf hn (.after h1 h2 h3)
    exact ⟨i, r, h1, h2, h3, rfl, moved S hv hf hn h1 h2 h3 C C₀ e e₀ (.inl h0)⟩
  · obtain ⟨j, r1, r2⟩ := (c.and (k I hI)).exists; omega

/-- Equal minima before and after a cut: one of the two windows is a point. -/
theorem tie_mid (S : Pt p z h) {n t u w} (hn : Here p z.1 n) (ht : IsCut h n t) (hu : IsCut h n u) (hw : IsCut h n w) (s : F14.Side) (h1 : ∀ᶠ j in atTop, Stp ((run p z h).stage j) n t < Stp ((run p z h).stage j) n u)
    (h2 : ∀ᶠ j in atTop, Stp ((run p z h).stage j) n u < Stp ((run p z h).stage j) n w) (he : ∀ᶠ j in atTop, (run p z h).low n t u s j = (run p z h).low n u w s j) : False := by
  have g := S.site.ready.base
  obtain ⟨a, v, hv, hf⟩ := follow g n hn
  obtain ⟨f₀, x, C₀, e₀⟩ := cut_seq S hv hf hn ht
  obtain ⟨f, θ, C, e⟩ := cut_seq S hv hf hn hu
  obtain ⟨f₁, y, C₁, e₁⟩ := cut_seq S hv hf hn hw
  have F := S.set3.fine a v hv
  have k1 : ∀ᶠ j in atTop, f₀ j < f j := by filter_upwards [h1, e₀, e] with j a b c; rwa [b.1, c.1] at a
  have k2 : ∀ᶠ j in atTop, f j < f₁ j := by filter_upwards [h2, e, e₁] with j a b c; rwa [b.1, c.1] at a
  have W₁ : Win p z.1 a v f₀ f x θ := ⟨C₀, C, k1.mono fun _ h => h.le⟩
  have W₂ : Win p z.1 a v f f₁ θ y := ⟨C, C₁, k2.mono fun _ h => h.le⟩
  obtain ⟨m, -, l1⟩ := mn_limit g hv F W₁ (num s)
  have l2 : Tendsto (fun j => (mn p z.1 a f f₁ (num s) j : ℝ) / p.scale j) atTop (𝓝 m) := l1.congr' (by
    filter_upwards [he, low_seq hn hf e₀ e s, low_seq hn hf e e₁ s] with j r1 r2 r3
    rw [r2, r3] at r1
    rw [show mn p z.1 a f₀ f (num s) j = mn p z.1 a f f₁ (num s) j by exact_mod_cast r1])
  exact mid_cut g hv F W₁ W₂ k1 k2 (num s) l1 l2
end run

end CriticalFK.P2113
#print axioms CriticalFK.P2113.tie_after
#print axioms CriticalFK.P2113.tie_before
#print axioms CriticalFK.P2113.tie_mid
