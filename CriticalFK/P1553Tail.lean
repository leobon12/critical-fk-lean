import CriticalFK.P1553Follow

/-! P1553: **one mate up to the end** (`follow`): the change of time is one shift for all later times, and one address of E follows. No probability here. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1553
open CriticalFK.I01
open P1552
open P598 (SameChild kid)

section Two
variable {W P O : Window} {w w' : Full} {V V' : Visits}

theorem follow (h : Good w V) (h' : Good w' V') (hF : Finish w V) (hF' : Finish w' V') (hR : Match W P O w V w' V') (hA : Arrivals P O w V w' V')
    (hPO : onSphere P ⊆ onSphere O) (hPW : onSphere P ⊆ onSphere W) {a : S12.Address} {u₀ : ℝ≥0} (hau : (V a).start ≤ u₀)
    (hu : (u₀ : ℝ≥0∞) < life w.2 (V a).caller (V a).goal) (hrem : remnant w.2 (V a).caller (V a).goal u₀ ⊆ onSphere P) :
    ∃ m k γ₀ H b, Follow P O w V (V a).caller (V a).goal u₀ w' V' m k γ₀ H b := by
  set n := (V a).caller with hn
  set j := (V a).goal with hj
  have hv : Visited V n := ⟨a,rfl⟩
  obtain ⟨m,k,haim,htar,hmate⟩ := hA n hv j u₀ hu hrem
  have hP : ∀ x, u₀ ≤ x → (x : ℝ≥0∞) < life w.2 n j → track w.2 n j x ∈ onSphere P := fun x h1 h2 => hrem (hF.around n hv j u₀ x h1 h2)
  have hi := h.level.inj n hv j
  -- the length of what is left
  obtain ⟨L,hL⟩ : ∃ L : ℝ≥0, life w.2 n j = L := ⟨_,(ENNReal.coe_toNNReal (hF.finite n hv j).ne).symm⟩
  have huL : u₀ < L := by rw [hL] at hu; exact_mod_cast hu
  obtain ⟨H,rfl⟩ := exists_add_of_le huL.le
  have hH : 0 < H := pos_of_lt_add_right huL
  have hlt : ∀ x : ℝ≥0, ((u₀ + x : ℝ≥0) : ℝ≥0∞) < life w.2 n j ↔ x < H := fun x => by
    rw [hL]; exact ⟨fun hx => (add_lt_add_iff_left u₀).1 (by exact_mod_cast hx),fun hx => by exact_mod_cast (add_lt_add_iff_left u₀).2 hx⟩
  have between : ∀ x < H, ∃ r : ℝ≥0, u₀ + x < r ∧ (r : ℝ≥0∞) < life w.2 n j := fun x hx => by
    obtain ⟨y,h1,h2⟩ := exists_between hx
    exact ⟨u₀ + y,(add_lt_add_iff_left _).2 h1,(hlt y).2 h2⟩
  -- the mates have one common shift
  obtain ⟨r₁,hr₁,hr₁'⟩ := between 0 hH
  rw [add_zero] at hr₁
  obtain ⟨ρ₁,M₁⟩ := hmate r₁ hr₁.le hr₁'
  have hm : Visited V' m := M₁.right
  have hi' := h'.level.inj m hm k
  have inP : ∀ r : ℝ≥0, (r : ℝ≥0∞) < life w.2 n j → ∀ x ∈ Icc u₀ r, track w.2 n j x ∈ onSphere P := fun r hr x hx =>
    hP x hx.1 (lt_of_le_of_lt (by exact_mod_cast hx.2) hr)
  obtain ⟨γ₀,hγ₁⟩ := together h.level h'.level hR.readouts hPO M₁ hr₁ (inP r₁ hr₁')
  obtain ⟨g₁,e₁⟩ := hγ₁ 0 (by rwa [add_zero])
  rw [add_zero, add_zero] at e₁
  rw [add_zero] at g₁
  have g₁' : (γ₀ : ℝ≥0∞) < life w'.2 m k := lt_trans (by exact_mod_cast g₁) M₁.alive'
  have key : ∀ r : ℝ≥0, u₀ < r → (r : ℝ≥0∞) < life w.2 n j → ∃ ρ, Mates O w.2 V n j r w'.2 V' m k ρ ∧
      ∀ x : ℝ≥0, u₀ + x < r → γ₀ + x < ρ ∧ track w'.2 m k (γ₀ + x) = track w.2 n j (u₀ + x) := fun r hr hr' => by
    obtain ⟨ρ,M⟩ := hmate r hr.le hr'
    obtain ⟨γ,hγ⟩ := together h.level h'.level hR.readouts hPO M hr (inP r hr')
    obtain ⟨g,e⟩ := hγ 0 (by rwa [add_zero])
    rw [add_zero, add_zero] at e
    rw [add_zero] at g
    obtain rfl := hi' (lt_trans (by exact_mod_cast g) M.alive') g₁' (e.trans e₁.symm)
    exact ⟨ρ,M,hγ⟩
  have run : ∀ x < H, ((γ₀ + x : ℝ≥0) : ℝ≥0∞) < life w'.2 m k ∧ track w'.2 m k (γ₀ + x) = track w.2 n j (u₀ + x) := fun x hx => by
    obtain ⟨r,h1,h2⟩ := between x hx
    obtain ⟨ρ,M,hγ⟩ := key r (lt_of_le_of_lt le_self_add h1) h2
    exact ⟨lt_trans (by exact_mod_cast (hγ x h1).1) M.alive',(hγ x h1).2⟩
  -- one address follows
  obtain ⟨b,hb⟩ := h'.coverings.covered m hm k γ₀ g₁'
  have hfol : ∀ x < H, Covers w'.2 V' m k (γ₀ + x) b := fun x hx => by
    obtain ⟨r,h1,h2⟩ := between x hx
    obtain ⟨ρ,M,hγ⟩ := key r (lt_of_le_of_lt le_self_add h1) h2
    exact stays h'.coverings hR.breaks M (inP r h2) hγ (fun y hy hyr => covers_self a (hau.trans hy) hyr h2) hb x h1
  have meet : ∀ x < H, ∃ r ρ, Meet P O w.2 V n j (u₀ + x) r w'.2 V' m k (γ₀ + x) ρ := fun x hx => by
    obtain ⟨r,h1,h2⟩ := between x hx
    obtain ⟨ρ,M,hγ⟩ := key r (lt_of_le_of_lt le_self_add h1) h2
    exact ⟨r,ρ,M,h1,(hγ x h1).1,(hγ x h1).2.symm,hP _ le_self_add ((hlt x).2 hx)⟩
  have hinc : ∀ σ, ∀ x < H, side w.2 n j σ (u₀ + x) - side w.2 n j σ u₀ = side w'.2 m k σ (γ₀ + x) - side w'.2 m k σ γ₀ := fun σ x hx => by
    obtain ⟨r,h1,h2⟩ := between x hx
    obtain ⟨ρ,M,hγ⟩ := key r (lt_of_le_of_lt le_self_add h1) h2
    exact (hR.readouts n j r m k ρ M u₀ x γ₀ x h1 (hγ x h1).1 e₁.symm (hγ x h1).2.symm fun z hz => inP r h2 z ⟨hz.1,hz.2.trans h1.le⟩).2 σ
      fun z hz hzj => (piece_in hz.1 (lt_of_le_of_lt (by exact_mod_cast hz.2) ((hlt x).2 hx)) hzj).trans (hrem.trans hPW)
  -- both begin at the time 0, or none
  have hzO : track w.2 n j u₀ ∈ onSphere O := hPO (hP u₀ le_rfl hu)
  have B1 : Before w.2 n j (track w.2 n j u₀) (track w.2 n j r₁) := ⟨_,_,hr₁.le,hr₁',rfl,rfl⟩
  have B2 : Before w'.2 m k (track w.2 n j u₀) (track w.2 n j r₁) := ⟨_,_,g₁.le,M₁.alive',e₁,M₁.point.symm⟩
  have hz : u₀ = 0 ↔ γ₀ = 0 := by
    constructor
    · intro e
      by_contra h0
      obtain ⟨y,hy,hyO⟩ := just_before (h'.level.cont m hm k) g₁' (by rw [e₁]; exact hzO) h0
      have hyl : (y : ℝ≥0∞) < life w'.2 m k := lt_trans (by exact_mod_cast hy) g₁'
      obtain ⟨x1,x2,hx,hx2,f1,f2⟩ := ((M₁.past _ hyO _ hzO).2 ⟨⟨y,γ₀,hy.le,g₁',rfl,e₁⟩,B2⟩).1
      obtain rfl := hi hx2 hu f2
      rw [e] at hx
      obtain rfl := le_antisymm hx zero_le
      rw [← e, ← e₁] at f1
      exact hy.ne (hi' hyl g₁' f1.symm)
    · intro e
      by_contra h0
      obtain ⟨y,hy,hyO⟩ := just_before (h.level.cont n hv j) hu hzO h0
      have hyl : (y : ℝ≥0∞) < life w.2 n j := lt_trans (by exact_mod_cast hy) hu
      obtain ⟨x1,x2,hx,hx2,f1,f2⟩ := ((M₁.past _ hyO _ hzO).1 ⟨⟨y,u₀,hy.le,hu,rfl,rfl⟩,B1⟩).1
      obtain rfl := hi' hx2 g₁' (f2.trans e₁.symm)
      rw [e] at hx
      obtain rfl := le_antisymm hx zero_le
      rw [← e, e₁] at f1
      exact hy.ne (hi hyl hu f1.symm)
  exact ⟨m,k,γ₀,H,b,hH,hL,hm,M₁.look,haim,htar,run,meet,hinc,hfol,hz⟩

end Two

end CriticalFK.P1553
#print axioms CriticalFK.P1553.follow
