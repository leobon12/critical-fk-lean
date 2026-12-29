import CriticalFK.P210Path

/-! P210 (Lemma 6.5): what is used of a branch in the planar arguments. `Ω` is the domain, `K` the
union of the cells, `V` the value of a cell, `g` the position on the boundary seen from the source
`x`, and `P` the run of the branch to the target `y`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace CriticalFK.P210
open IGBlueprint IGBlueprint.Lib

/-- The open boundary arc between two points of a side. -/
def Bas (Ω : Set Sph) (g : Sph → ℝ) (x : Sph) (s : Side) (A B : Sph) : Set Sph :=
  {w | w ∈ closure Ω ∧ w ∉ Ω ∧ w ≠ x ∧ s.sign * g A < s.sign * g w ∧ s.sign * g w < s.sign * g B}

/-- A pocket of a branch. -/
structure Pkt (Ω K : Set Sph) (V g : Sph → ℝ) (x y : Sph) (P : ℝ → Sph) (s : Side) (a b : ℝ) (D : Set Sph) : Prop where
  lo : 0 < a
  lt : a < b
  hi : b < 1
  ca : P a ∉ Ω
  cb : P b ∉ Ω
  sab : s.sign * g (P a) < s.sign * g (P b)
  sb : s.sign * g (P b) < s.sign * g y
  free : ∀ t ∈ Ioo a b, P t ∉ Ω → s.sign * g y < s.sign * g (P t)
  opn : IsOpen D
  con : IsConnected D
  sub : D ⊆ Ω
  miss : ∀ t, P t ∉ D
  cl : closure D ⊆ D ∪ Bas Ω g x s (P a) (P b) ∪ P '' Icc a b
  arc : P '' Icc a b ⊆ closure D
  base : Bas Ω g x s (P a) (P b) ⊆ closure D
  bn : (Bas Ω g x s (P a) (P b)).Nonempty
  det : ∀ w ∈ Bas Ω g x s (P a) (P b), ∃ N, IsOpen N ∧ w ∈ N ∧ N ∩ Ω ⊆ D
  misB : ∀ t, P t ∉ Bas Ω g x s (P a) (P b)
  arcB : ∀ t ∈ Ioo a b, P t ∉ closure (Bas Ω g x s (P a) (P b))
  fst : ∃ r ∈ Ioc a b, Exc Ω P a r
  cell : ∃ E, E ⊆ D ∧ E ⊆ K ∧ E.Nonempty ∧ IsPreconnected E ∧ (∀ e ∈ E, V e = s.sign * lam 4) ∧
    ∀ t ∈ Ioo a b, ∃ N, IsOpen N ∧ P t ∈ N ∧ N ∩ D ⊆ E

structure Br (Ω K : Set Sph) (V g : Sph → ℝ) (x y : Sph) (P : ℝ → Sph) : Prop where
  opn : IsOpen Ω
  con : IsPreconnected Ω
  cont : Continuous P
  inj : InjOn P (Icc 0 1)
  proj : ∀ t, ∃ u ∈ Icc (0 : ℝ) 1, P u = P t
  start : P 0 = x
  fin : P 1 = y
  mem : ∀ t, P t ∈ closure Ω
  off : ∀ t, P t ∉ K
  x_off : x ∉ Ω
  y_off : y ∉ Ω
  ginj : ∀ w ∈ closure Ω, w ∉ Ω → w ≠ x → ∀ v ∈ closure Ω, v ∉ Ω → v ≠ x → g w = g v → w = v
  slim : ∀ a b, 0 ≤ a → a < b → b ≤ 1 → ∃ t ∈ Ioo a b, P t ∈ Ω
  mono : ∀ s : Side, ∀ t u, 0 < t → t < u → u ≤ 1 → P t ∉ Ω → P u ∉ Ω → s.sign * g (P t) ≤ s.sign * g y → s.sign * g (P u) ≤ s.sign * g y →
    s.sign * g (P t) < s.sign * g (P u)
  ex : ∀ s : Side, ∀ t ∈ Ioo (0 : ℝ) 1, P t ∈ Ω → ∃ a b D, Pkt Ω K V g x y P s a b D ∧ t ∈ Ioo a b
  loc : ∀ S : Set Sph, IsPreconnected S → S.Nonempty → S ⊆ closure Ω → (∀ t, P t ∉ S) →
    ∃ s a b D, Pkt Ω K V g x y P s a b D ∧ S ⊆ D ∪ Bas Ω g x s (P a) (P b)
  on : ∀ S : Set Sph, IsPreconnected S → S ⊆ Ω → Disjoint S K → (∃ t, P t ∈ S) → S ⊆ P '' Icc 0 1

variable {Ω K : Set Sph} {V g : Sph → ℝ} {x y y' : Sph} {P Q : ℝ → Sph} {s : Side} {a b : ℝ} {D : Set Sph}

/-- A set in a pocket which misses the cells does not come near the inner part of the arc. -/
theorem Pkt.far (h : Pkt Ω K V g x y P s a b D) {S : Set Sph} (hS : S ⊆ D ∪ Bas Ω g x s (P a) (P b)) (hK : Disjoint (S ∩ Ω) K) {t : ℝ} (ht : t ∈ Ioo a b) :
    P t ∉ closure S := by
  intro hcl
  obtain ⟨E, -, hEK, -, -, -, hn⟩ := h.cell
  obtain ⟨N, hN, h1, h2⟩ := hn t ht
  obtain ⟨u, ⟨huN, huB⟩, huS⟩ := mem_closure_iff.1 hcl _ (hN.inter isClosed_closure.isOpen_compl) ⟨h1, h.arcB t ht⟩
  rcases hS huS with hu | hu
  · exact disjoint_left.1 hK ⟨huS, h.sub hu⟩ (hEK (h2 ⟨huN, hu⟩))
  · exact huB (subset_closure hu)

/-- Where the pocket meets the curve. -/
theorem Pkt.back (h : Pkt Ω K V g x y P s a b D) {S : Set Sph} (hS : S ⊆ D ∪ Bas Ω g x s (P a) (P b)) (hK : Disjoint (S ∩ Ω) K) {t : ℝ}
    (hw : P t ∈ closure S) : P t = P a ∨ P t = P b := by
  have hD : P t ∈ closure D := closure_minimal (hS.trans (union_subset subset_closure h.base)) isClosed_closure hw
  rcases h.cl hD with (h1 | h1) | ⟨u, hu, e⟩
  · exact absurd h1 (h.miss t)
  · exact absurd h1 (h.misB t)
  · rw [← e] at hw ⊢
    rcases hu.1.eq_or_lt with e | e
    · exact Or.inl (by rw [e])
    · rcases hu.2.eq_or_lt with e' | e'
      · exact Or.inr (by rw [e'])
      · exact absurd hw (h.far hS hK ⟨e, e'⟩)

theorem Pkt.icc (h : Pkt Ω K V g x y P s a b D) {t : ℝ} (ht : t ∈ Icc a b) : t ∈ Icc (0 : ℝ) 1 := ⟨h.lo.le.trans ht.1, ht.2.trans h.hi.le⟩

/-- Where such a set touches the boundary or the curve. -/
theorem Pkt.touch (h : Pkt Ω K V g x y P s a b D) {S : Set Sph} (hS : S ⊆ D ∪ Bas Ω g x s (P a) (P b)) (hK : Disjoint (S ∩ Ω) K) {w : Sph}
    (hw : w ∈ closure S) (hwΩ : w ∉ Ω) : w ∈ Bas Ω g x s (P a) (P b) ∨ w = P a ∨ w = P b := by
  have hD : w ∈ closure D := closure_minimal (hS.trans (union_subset subset_closure h.base)) isClosed_closure hw
  rcases h.cl hD with (h1 | h1) | ⟨t, ht, rfl⟩
  · exact absurd (h.sub h1) hwΩ
  · exact Or.inl h1
  · rcases ht.1.eq_or_lt with e | e
    · exact Or.inr (Or.inl (by rw [e]))
    · rcases ht.2.eq_or_lt with e' | e'
      · exact Or.inr (Or.inr (by rw [e']))
      · exact absurd hw (h.far hS hK ⟨e, e'⟩)

/-- A pocket is determined by one point of it or of its base. -/
theorem Br.uniq (_hP : Br Ω K V g x y P) (s : Side) (a b : ℝ) (D : Set Sph) (s' : Side) (a' b' : ℝ) (D' : Set Sph) (h : Pkt Ω K V g x y P s a b D)
    (h' : Pkt Ω K V g x y P s' a' b' D') (hn : ((D ∪ Bas Ω g x s (P a) (P b)) ∩ (D' ∪ Bas Ω g x s' (P a') (P b'))).Nonempty) :
    s = s' ∧ a = a' ∧ b = b' ∧ D = D' := by
  have hDD : (D ∩ D').Nonempty := by
    obtain ⟨w, hw | hw, hw' | hw'⟩ := hn
    · exact ⟨w, hw, hw'⟩
    · exact absurd (h.sub hw) hw'.2.1
    · exact absurd (h'.sub hw') hw.2.1
    · obtain ⟨N, hN, h1, h2⟩ := h.det w hw
      obtain ⟨N', hN', h1', h2'⟩ := h'.det w hw'
      obtain ⟨u, hu, huΩ⟩ := mem_closure_iff.1 hw.1 _ (hN.inter hN') ⟨h1, h1'⟩
      exact ⟨u, h2 ⟨hu.1, huΩ⟩, h2' ⟨hu.2, huΩ⟩⟩
  have key : ∀ {s s' : Side} {a b a' b' : ℝ} {D D' : Set Sph}, Pkt Ω K V g x y P s a b D → Pkt Ω K V g x y P s' a' b' D' → (D ∩ D').Nonempty → D ⊆ D' := by
    intro s s' a b a' b' D D' h h' hn
    refine conn_sub h.con.isPreconnected (fun w hw => ⟨D', h'.opn, hw.2, inter_subset_left⟩) (fun w hw hcl => ?_) hn
    rcases h'.cl hcl with (h1 | h1) | ⟨u, -, e⟩
    · exact h1
    · exact absurd (h.sub hw) h1.2.1
    · exact absurd (e ▸ hw) (h.miss u)
  have e : D = D' := Subset.antisymm (key h h' hDD) (key h' h (inter_comm D D' ▸ hDD))
  subst e
  have icc : ∀ {s s' : Side} {a b a' b' : ℝ}, Pkt Ω K V g x y P s a b D → Pkt Ω K V g x y P s' a' b' D → ∀ t ∈ Icc a b, t ∈ Icc a' b' := by
    intro s s' a b a' b' h h' t ht
    rcases h'.cl (h.arc ⟨t, ht, rfl⟩) with (h1 | h1) | ⟨u, hu, e⟩
    · exact absurd h1 (h'.miss t)
    · exact absurd h1 (h'.misB t)
    · have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨h.lo.le.trans ht.1, ht.2.trans h.hi.le⟩
      have hu01 : u ∈ Icc (0 : ℝ) 1 := ⟨h'.lo.le.trans hu.1, hu.2.trans h'.hi.le⟩
      exact _hP.inj hu01 ht01 e ▸ hu
  have ea : a = a' := le_antisymm (icc h' h a' ⟨le_rfl, h'.lt.le⟩).1 (icc h h' a ⟨le_rfl, h.lt.le⟩).1
  have eb : b = b' := le_antisymm (icc h h' b ⟨h.lt.le, le_rfl⟩).2 (icc h' h b' ⟨h'.lt.le, le_rfl⟩).2
  refine ⟨?_, ea, eb, rfl⟩
  subst ea eb
  have h1 := h.sab
  have h2 := h'.sab
  cases s <;> cases s' <;> first | rfl | (simp only [Side.sign] at h1 h2; exfalso; linarith)

/-- A pocket is determined by its side and one time of its arc. -/
theorem Br.uniqT (hP : Br Ω K V g x y P) (s : Side) (a b : ℝ) (D : Set Sph) (a' b' : ℝ) (D' : Set Sph) (t : ℝ) (h : Pkt Ω K V g x y P s a b D)
    (h' : Pkt Ω K V g x y P s a' b' D') (ht : t ∈ Ioo a b) (ht' : t ∈ Ioo a' b') : a = a' ∧ b = b' ∧ D = D' := by
  have key : ∀ {a b a' b' : ℝ} {D D' : Set Sph}, Pkt Ω K V g x y P s a b D → Pkt Ω K V g x y P s a' b' D' → t ∈ Ioo a b → t ∈ Ioo a' b' → a' ≤ a ∧ b ≤ b' := by
    intro a b a' b' D D' h h' ht ht'
    have h1 := h'.sab
    have h2 := h'.sb
    refine ⟨not_lt.1 fun hlt => ?_, not_lt.1 fun hlt => ?_⟩
    · have := h.free a' ⟨hlt, ht'.1.trans ht.2⟩ h'.ca; linarith
    · have := h.free b' ⟨ht.1.trans ht'.2, hlt⟩ h'.cb; linarith
  obtain ⟨c1, c2⟩ := key h h' ht ht'
  obtain ⟨c3, c4⟩ := key h' h ht' ht
  have ea := le_antisymm c3 c1
  have eb := le_antisymm c2 c4
  subst ea eb
  obtain ⟨w, hw⟩ := h.bn
  exact ⟨rfl, rfl, (hP.uniq _ _ _ _ _ _ _ _ h h' ⟨w, Or.inr hw, Or.inr hw⟩).2.2.2⟩

theorem Br.path_off (h : Br Ω K V g x y P) (S : Set ℝ) : Disjoint (P '' S ∩ Ω) K :=
  disjoint_left.2 fun _ ⟨⟨t, _, e⟩, _⟩ hk => h.off t (e ▸ hk)

theorem Br.excs (h : Br Ω K V g x y P) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hin : P t ∈ Ω) : ∃ a b, Exc Ω P a b ∧ t ∈ Ioo a b :=
  exists_exc h.opn h.cont (h.start ▸ h.x_off) (h.fin ▸ h.y_off) ht hin

theorem Exc.ends {u v : ℝ} (hP : Continuous P) (h : Exc Ω P u v) : closure (P '' Ioo u v) \ Ω = {P u, P v} := by
  rw [ioo_closure hP h.lt]
  ext w
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, hn⟩
    rcases ht.1.eq_or_lt with e | e
    · exact Or.inl (by rw [e])
    · rcases ht.2.eq_or_lt with e' | e'
      · exact Or.inr (by rw [e']; rfl)
      · exact absurd (h.inside t ⟨e, e'⟩) hn
  · rintro (rfl | rfl)
    · exact ⟨⟨u, ⟨le_rfl, h.lt.le⟩, rfl⟩, h.left⟩
    · exact ⟨⟨v, ⟨h.lt.le, le_rfl⟩, rfl⟩, h.right⟩

/-- **Two branches which meet inside share the excursion.** -/
theorem share (hP : Br Ω K V g x y P) (hQ : Br Ω K V g x y' Q) {a b : ℝ} (h : Exc Ω Q a b) {t u : ℝ} (ht : t ∈ Ioo a b) (hu : u ∈ Icc (0 : ℝ) 1)
    (e : P u = Q t) : ∃ v w, Exc Ω P v w ∧ u ∈ Ioo v w ∧ P '' Ioo v w = Q '' Ioo a b ∧ ({P v, P w} : Set Sph) = {Q a, Q b} := by
  have h0 : Q '' Ioo a b ⊆ Ω := by rintro _ ⟨r, hr, rfl⟩; exact h.inside r hr
  have h1 : Q '' Ioo a b ⊆ P '' Icc 0 1 := hP.on _ (ioo_conn hQ.cont) h0
    (disjoint_left.2 fun _ ⟨r, _, e⟩ hk => hQ.off r (e ▸ hk)) ⟨u, e ▸ mem_image_of_mem _ ht⟩
  obtain ⟨v, w, hvw, huv⟩ := hP.excs hu (e ▸ h.inside t ht)
  have h2 : P '' Ioo v w ⊆ Ω := by rintro _ ⟨r, hr, rfl⟩; exact hvw.inside r hr
  have h3 : P '' Ioo v w ⊆ Q '' Icc 0 1 := hQ.on _ (ioo_conn hP.cont) h2
    (disjoint_left.2 fun _ ⟨r, _, e⟩ hk => hP.off r (e ▸ hk)) ⟨t, e ▸ mem_image_of_mem _ huv⟩
  have h4 : P '' Ioo v w = Q '' Ioo a b :=
    Subset.antisymm (h.sub hQ.cont hQ.inj (ioo_conn hP.cont) h2 h3 ⟨P u, mem_image_of_mem _ huv, t, ht, e.symm⟩)
      (hvw.sub hP.cont hP.inj (ioo_conn hQ.cont) h0 h1 ⟨Q t, mem_image_of_mem _ ht, u, huv, e⟩)
  exact ⟨v, w, hvw, huv, h4, by rw [← hvw.ends hP.cont, ← h.ends hQ.cont, h4]⟩

/-- **An excursion of `Q` between whose ends `P` touches the boundary lies on `P`.** -/
theorem meets (hP : Br Ω K V g x y P) (hQ : Br Ω K V g x y' Q) {a b : ℝ} (h : Exc Ω Q a b) (ha : Q a ≠ x) (hb : Q b ≠ x) {t : ℝ}
    (htΩ : P t ∉ Ω) (htx : P t ≠ x) (hg : g (P t) ∈ Ioo (g (Q a)) (g (Q b)) ∨ g (P t) ∈ Ioo (g (Q b)) (g (Q a))) :
    ∃ r ∈ Ioo a b, ∃ u ∈ Icc (0 : ℝ) 1, P u = Q r := by
  by_contra hcon
  push Not at hcon
  have h0 : Q '' Ioo a b ⊆ Ω := by rintro _ ⟨r, hr, rfl⟩; exact h.inside r hr
  have hK := hQ.path_off (Ioo a b)
  have hoff : ∀ t, P t ∉ Q '' Ioo a b := by
    rintro t ⟨r, hr, e⟩
    obtain ⟨u, hu, e'⟩ := hP.proj t
    exact hcon r hr u hu (e'.trans e.symm)
  obtain ⟨s, a', b', D, hD, hS⟩ := hP.loc _ (ioo_conn hQ.cont) ((nonempty_Ioo.2 h.lt).image _) (h0.trans subset_closure) hoff
  have key : ∀ w ∈ ({Q a, Q b} : Set Sph), s.sign * g (P a') ≤ s.sign * g w ∧ s.sign * g w ≤ s.sign * g (P b') := by
    intro w hw
    rw [← h.ends hQ.cont] at hw
    rcases hD.touch hS hK hw.1 hw.2 with h1 | rfl | rfl
    · exact ⟨h1.2.2.2.1.le, h1.2.2.2.2.le⟩
    · exact ⟨le_rfl, hD.sab.le⟩
    · exact ⟨hD.sab.le, le_rfl⟩
  obtain ⟨a1, a2⟩ := key _ (Or.inl rfl)
  obtain ⟨b1, b2⟩ := key _ (Or.inr rfl)
  refine hD.misB t ⟨hP.mem t, htΩ, htx, ?_⟩
  cases s <;> simp only [Side.sign] at a1 a2 b1 b2 ⊢ <;> rcases hg with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith

end CriticalFK.P210
