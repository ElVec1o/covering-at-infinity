import Mathlib

/-!
# Theorem C: covering at infinity from covering one dimension down

Definitions follow L. Rifford, *On the time for a runner to get lonely*, arXiv:2111.13688v2:
`K(δ) = ⋃_{k ∈ ℕ} k + [δ, 1 - δ]`, `K_{⟦0,N-1⟧}(δ)` the union over `k < N`, and
Definition 1: `N_d` is the least `N ≥ 1` with `[1,∞)^d ⊆ K^d(δ_d) / K_{⟦0,N-1⟧}(δ_d)`,
`δ_d = 1/(d+2)`, and `∞` if there is no such `N`.

Main results:
* `theoremC`: if all `(d-1)`-tuples of speeds `≥ 1` are covered in `N` rounds at level `l' > l`,
  then there is `R` such that all `d`-tuples with a speed `> R` are covered in `N` rounds at `l`.
* `coveringAtInfinity_of_riffordN`: the case `N = N_{d-1} < ∞`, level `δ_d`.
* `riffordN_one`, `coveringAtInfinity_two`: an unconditional instance (`d = 2`).
-/

open Filter Topology Real intervalIntegral

namespace CoveringAtInfinity

/-! ## Definitions -/

/-- Rifford's `K(δ)`. -/
def K (δ : ℝ) : Set ℝ := {x | ∃ k : ℕ, (k : ℝ) + δ ≤ x ∧ x ≤ (k : ℝ) + 1 - δ}

/-- Rifford's `K_{⟦0,N-1⟧}(δ)`: the first `N` rounds. -/
def KRounds (N : ℕ) (δ : ℝ) : Set ℝ :=
  {x | ∃ k : ℕ, k < N ∧ (k : ℝ) + δ ≤ x ∧ x ≤ (k : ℝ) + 1 - δ}

/-- `z ∈ K^d(δ) / K_{⟦0,N-1⟧}(δ)`. -/
def Covered {d : ℕ} (N : ℕ) (δ : ℝ) (z : Fin d → ℝ) : Prop :=
  ∃ t ∈ KRounds N δ, ∀ i, t * z i ∈ K δ

/-- Rifford's `δ_d`. -/
noncomputable def delta (d : ℕ) : ℝ := 1 / ((d : ℝ) + 2)

/-- The set of admissible numbers of rounds in Definition 1. -/
def admissible (d : ℕ) : Set ℕ :=
  {N | 1 ≤ N ∧ ∀ z : Fin d → ℝ, (∀ i, 1 ≤ z i) → Covered N (delta d) z}

/-- Rifford's `N_d` (Definition 1), `⊤` when no number of rounds works. -/
noncomputable def riffordN (d : ℕ) : ℕ∞ := sInf ((fun n : ℕ => (n : ℕ∞)) '' admissible d)

/-! ## Distance to the nearest integer -/

/-- Distance to the nearest integer. -/
noncomputable def nd (x : ℝ) : ℝ := |x - round x|

lemma le_nd_of_mem_K {δ x : ℝ} (hδ : 0 < δ) (h : x ∈ K δ) : δ ≤ nd x := by
  obtain ⟨k, h1, h2⟩ := h
  have hf : ⌊x⌋ = (k : ℤ) := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have hfr : Int.fract x = x - k := by
    rw [Int.fract, hf]; push_cast; ring
  unfold nd
  rw [abs_sub_round_eq_min, hfr]
  exact le_min (by linarith) (by linarith)

lemma mem_K_of_le_nd {δ x : ℝ} (hx : 0 ≤ x) (h : δ ≤ nd x) : x ∈ K δ := by
  unfold nd at h
  rw [abs_sub_round_eq_min] at h
  have h1 := le_trans h (min_le_left _ _)
  have h2 := le_trans h (min_le_right _ _)
  refine ⟨⌊x⌋₊, ?_⟩
  have hf : ((⌊x⌋₊ : ℕ) : ℝ) = (⌊x⌋ : ℝ) := natCast_floor_eq_intCast_floor hx
  rw [hf]
  have := Int.floor_add_fract x
  constructor <;> linarith

lemma nd_neg (x : ℝ) : nd (-x) = nd x := by
  have key : ∀ y : ℝ, nd (-y) ≤ nd y := by
    intro y
    unfold nd
    refine le_trans (round_le (-y) (-round y)) (le_of_eq ?_)
    rw [← abs_neg]; push_cast; ring_nf
  refine le_antisymm (key x) ?_
  have := key (-x)
  rwa [neg_neg] at this

lemma nd_le_add (x y : ℝ) : nd y ≤ nd x + nd (x - y) := by
  unfold nd
  refine le_trans (round_le y (round x - round (x - y))) ?_
  have e : y - ((round x - round (x - y) : ℤ) : ℝ)
      = (x - round x) - ((x - y) - round (x - y)) := by push_cast; ring
  rw [e]
  exact abs_sub _ _

lemma cos_two_pi_nd (x : ℝ) : cos (2 * π * x) = cos (2 * π * nd x) := by
  have h : cos (2 * π * x) = cos (2 * π * (x - round x)) := by
    rw [← cos_sub_int_mul_two_pi (2 * π * x) (round x)]
    ring_nf
  rw [h]
  unfold nd
  rw [← cos_abs, abs_mul, abs_of_pos two_pi_pos]

/-! ## The kernel `∏ ((1 + cos 2π x_k)/2)^M` and its expansion -/

noncomputable def coef (M j : ℕ) : ℝ := ((2 * M).choose j : ℝ) / 4 ^ M

lemma coef_nonneg (M j : ℕ) : 0 ≤ coef M j := by unfold coef; positivity

lemma one_factor (M : ℕ) (x : ℝ) :
    ((((1 + cos (2 * π * x)) / 2) ^ M : ℝ) : ℂ)
      = ∑ j : Fin (2 * M + 1), (coef M j : ℂ) *
          Complex.exp ((2 * π * (((j : ℕ) : ℝ) - M) * x : ℝ) * Complex.I) := by
  set θ : ℂ := ((π * x : ℝ) : ℂ) with hθ
  have h1 : (1 + cos (2 * π * x)) / 2 = cos (π * x) ^ 2 := by
    rw [cos_sq]; ring_nf
  have h2 : ((cos (π * x) : ℝ) : ℂ)
      = (Complex.exp (θ * Complex.I) + Complex.exp (-θ * Complex.I)) / 2 := by
    rw [Complex.ofReal_cos, ← hθ, Complex.cos]
  rw [h1, ← pow_mul, Complex.ofReal_pow, h2, div_pow, add_pow,
    ← Fin.sum_univ_eq_sum_range (fun m => Complex.exp (θ * Complex.I) ^ m *
      Complex.exp (-θ * Complex.I) ^ (2 * M - m) * (((2 * M).choose m : ℕ) : ℂ)) (2 * M + 1),
    Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : (j : ℕ) ≤ 2 * M := by omega
  have hexp : Complex.exp (θ * Complex.I) ^ (j : ℕ) *
      Complex.exp (-θ * Complex.I) ^ (2 * M - (j : ℕ))
      = Complex.exp ((2 * π * (((j : ℕ) : ℝ) - M) * x : ℝ) * Complex.I) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    rw [hθ, Nat.cast_sub hj]
    push_cast
    ring
  have h4 : (2 : ℂ) ^ (2 * M) = 4 ^ M := by rw [pow_mul]; norm_num
  rw [hexp, h4]
  unfold coef
  push_cast
  ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def kernel (M : ℕ) (x : ι → ℝ) : ℝ := ∏ k, ((1 + cos (2 * π * x k)) / 2) ^ M

noncomputable def wt (M : ℕ) (f : ι → Fin (2 * M + 1)) : ℝ := ∏ k, coef M (f k)

noncomputable def mode (M : ℕ) (f : ι → Fin (2 * M + 1)) (k : ι) : ℤ := ((f k : ℕ) : ℤ) - M

lemma kernel_expand (M : ℕ) (x : ι → ℝ) :
    kernel M x = ∑ f : ι → Fin (2 * M + 1),
      wt M f * cos (2 * π * ∑ k, (mode M f k : ℝ) * x k) := by
  have h : ((kernel M x : ℝ) : ℂ) = ∑ f : ι → Fin (2 * M + 1),
      (wt M f : ℂ) * Complex.exp ((2 * π * ∑ k, (mode M f k : ℝ) * x k : ℝ) * Complex.I) := by
    unfold kernel
    rw [Complex.ofReal_prod]
    simp_rw [one_factor]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
    unfold wt mode
    rw [Complex.ofReal_prod]
    congr 2
    rw [Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    ring
  have h' := congrArg Complex.re h
  rw [Complex.ofReal_re, Complex.re_sum] at h'
  rw [h']
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

lemma kernel_le (M : ℕ) (x : ι → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (k0 : ι) (hk : ε < nd (x k0)) :
    kernel M x ≤ ((1 + cos (2 * π * ε)) / 2) ^ M := by
  have h01 : ∀ y : ℝ, 0 ≤ (1 + cos y) / 2 ∧ (1 + cos y) / 2 ≤ 1 := by
    intro y
    have := neg_one_le_cos y
    have := cos_le_one y
    constructor <;> linarith
  unfold kernel
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k0)]
  have hrest : (∏ k ∈ Finset.univ.erase k0, ((1 + cos (2 * π * x k)) / 2) ^ M) ≤ 1 :=
    Finset.prod_le_one (fun k _ => pow_nonneg (h01 _).1 M)
      (fun k _ => pow_le_one₀ (h01 _).1 (h01 _).2)
  have hcos : cos (2 * π * x k0) ≤ cos (2 * π * ε) := by
    rw [cos_two_pi_nd]
    have hhalf : nd (x k0) ≤ 1 / 2 := abs_sub_round _
    apply cos_le_cos_of_nonneg_of_le_pi
    · exact mul_nonneg two_pi_pos.le hε
    · nlinarith [pi_pos]
    · exact mul_le_mul_of_nonneg_left hk.le two_pi_pos.le
  calc ((1 + cos (2 * π * x k0)) / 2) ^ M *
        ∏ k ∈ Finset.univ.erase k0, ((1 + cos (2 * π * x k)) / 2) ^ M
      ≤ ((1 + cos (2 * π * x k0)) / 2) ^ M * 1 :=
        mul_le_mul_of_nonneg_left hrest (pow_nonneg (h01 _).1 M)
    _ ≤ ((1 + cos (2 * π * ε)) / 2) ^ M := by
        rw [mul_one]
        exact pow_le_pow_left₀ (h01 _).1 (by linarith) M

lemma exists_M (n : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∃ M : ℕ, q ^ M < (1 / (2 * (M : ℝ) + 1)) ^ n := by
  have h := tendsto_pow_const_mul_const_pow_of_abs_lt_one n (r := q)
    (by rw [abs_of_nonneg hq0]; exact hq1)
  have h3 : (0 : ℝ) < 1 / 3 ^ n := by positivity
  obtain ⟨M, hM, hM1⟩ := ((h.eventually_lt_const h3).and (eventually_ge_atTop 1)).exists
  refine ⟨M, ?_⟩
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  rw [div_pow, one_pow, lt_div_iff₀ (by positivity)]
  have hle : (2 * (M : ℝ) + 1) ^ n ≤ 3 ^ n * (M : ℝ) ^ n := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) n
  calc q ^ M * (2 * (M : ℝ) + 1) ^ n ≤ q ^ M * (3 ^ n * (M : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_left hle (pow_nonneg hq0 M)
    _ = 3 ^ n * ((M : ℝ) ^ n * q ^ M) := by ring
    _ < 3 ^ n * (1 / 3 ^ n) := mul_lt_mul_of_pos_left hM (by positivity)
    _ = 1 := by field_simp

/-! ## Averages over short time segments -/

lemma integral_tendsto_zero {α : Type*} {F : Filter α} {a b : α → ℝ} (r : ℝ)
    (ha : Tendsto (fun n => |a n|) F atTop) :
    Tendsto (fun n => ∫ τ in (0:ℝ)..r, cos (2 * π * (τ * a n - b n))) F (𝓝 0) := by
  have hbound : ∀ᶠ n in F,
      ‖∫ τ in (0:ℝ)..r, cos (2 * π * (τ * a n - b n))‖ ≤ |a n|⁻¹ := by
    filter_upwards [ha.eventually_ge_atTop 1] with n hn
    have hc : 2 * π * a n ≠ 0 := by
      have : a n ≠ 0 := by
        intro h; rw [h, abs_zero] at hn; linarith
      exact mul_ne_zero two_pi_pos.ne' this
    have he : (fun τ : ℝ => cos (2 * π * (τ * a n - b n)))
        = fun τ => cos ((2 * π * a n) * τ - 2 * π * b n) := by
      funext τ; ring_nf
    rw [he, intervalIntegral.integral_comp_mul_sub (f := cos) hc, integral_cos, smul_eq_mul,
      norm_mul, norm_inv, Real.norm_eq_abs, Real.norm_eq_abs]
    have h2 : |sin (2 * π * a n * r - 2 * π * b n) - sin (2 * π * a n * 0 - 2 * π * b n)| ≤ 2 := by
      refine le_trans (abs_sub _ _) ?_
      have := abs_sin_le_one (2 * π * a n * r - 2 * π * b n)
      have := abs_sin_le_one (2 * π * a n * 0 - 2 * π * b n)
      linarith
    have h3 : |2 * π * a n| = 2 * π * |a n| := by rw [abs_mul, abs_of_pos two_pi_pos]
    have hapos : 0 < |a n| := lt_of_lt_of_le one_pos hn
    rw [h3]
    refine le_trans (mul_le_mul_of_nonneg_left h2 (by positivity)) ?_
    rw [mul_inv, mul_right_comm]
    have : (2 * π)⁻¹ * 2 ≤ 1 := by
      rw [inv_mul_le_iff₀ two_pi_pos]
      nlinarith [pi_gt_three]
    calc (2 * π)⁻¹ * 2 * |a n|⁻¹ ≤ 1 * |a n|⁻¹ :=
          mul_le_mul_of_nonneg_right this (inv_nonneg.2 hapos.le)
      _ = |a n|⁻¹ := one_mul _
  exact squeeze_zero_norm' hbound (tendsto_inv_atTop_zero.comp ha)

lemma integral_tendsto_conv {α : Type*} {F : Filter α} {a b : α → ℝ} (r β : ℝ)
    (ha : Tendsto a F (𝓝 β)) (hb : Tendsto b F (𝓝 0)) :
    Tendsto (fun n => ∫ τ in (0:ℝ)..r, cos (2 * π * (τ * a n - b n))) F
      (𝓝 (∫ τ in (0:ℝ)..r, cos (2 * π * (τ * β - 0)))) := by
  have hc : Continuous fun p : ℝ × ℝ => ∫ τ in (0:ℝ)..r, cos (2 * π * (τ * p.1 - p.2)) := by
    have hu : Continuous (Function.uncurry fun (p : ℝ × ℝ) (τ : ℝ) =>
        cos (2 * π * (τ * p.1 - p.2))) := by
      unfold Function.uncurry
      fun_prop
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : ℝ × ℝ) (τ : ℝ) => cos (2 * π * (τ * p.1 - p.2))) hu 0 r
  exact Tendsto.comp (g := fun p : ℝ × ℝ => ∫ τ in (0:ℝ)..r, cos (2 * π * (τ * p.1 - p.2)))
    (f := fun n => (a n, b n)) (hc.tendsto (β, 0)) (ha.prodMk_nhds hb)

lemma half_le_cos {τ b B : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1 / (2 * π * (B + 1))) (h2 : |b| ≤ B) :
    1 / 2 ≤ cos (2 * π * (τ * b - 0)) := by
  have hB : 0 < B + 1 := by have := abs_nonneg b; linarith
  have h3 : τ * (2 * π * (B + 1)) ≤ 1 :=
    (le_div_iff₀ (mul_pos two_pi_pos hB)).1 h1
  have h4 : τ * |b| ≤ τ * (B + 1) := mul_le_mul_of_nonneg_left (by linarith) h0
  have hsmall : |2 * π * (τ * b - 0)| ≤ 1 := by
    rw [sub_zero, abs_mul, abs_of_pos two_pi_pos, abs_mul, abs_of_nonneg h0]
    have := mul_le_mul_of_nonneg_left h4 two_pi_pos.le
    nlinarith
  have := one_sub_sq_div_two_le_cos (x := 2 * π * (τ * b - 0))
  have hsq : (2 * π * (τ * b - 0)) ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 hsmall
  linarith

/-- Uniform Kronecker–Weyl on short segments, with moving targets. -/
theorem short_segment {α : Type*} {F : Filter α} (u z : α → ι → ℝ)
    (h : ∀ m : ι → ℤ, Tendsto (fun a => |∑ k, (m k : ℝ) * u a k|) F atTop ∨
      ((∃ β, Tendsto (fun a => ∑ k, (m k : ℝ) * u a k) F (𝓝 β)) ∧
        Tendsto (fun a => ∑ k, (m k : ℝ) * z a k) F (𝓝 0)))
    {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) :
    ∀ᶠ a in F, ∃ τ, 0 ≤ τ ∧ τ ≤ ρ ∧ ∀ k, nd (τ * u a k - z a k) ≤ ε := by
  classical
  rcases F.eq_or_neBot with rfl | hF
  · exact eventually_bot
  set ε' := min ε (1 / 2) with hε'
  have hε'0 : 0 < ε' := lt_min hε (by norm_num)
  set q := (1 + cos (2 * π * ε')) / 2 with hq
  have hq0 : 0 ≤ q := by
    have := neg_one_le_cos (2 * π * ε'); rw [hq]; linarith
  have hq1 : q < 1 := by
    have hlt : cos (2 * π * ε') < cos 0 := by
      apply cos_lt_cos_of_nonneg_of_le_pi le_rfl
      · have : ε' ≤ 1 / 2 := min_le_right _ _
        nlinarith [pi_pos]
      · exact mul_pos two_pi_pos hε'0
    rw [cos_zero] at hlt
    rw [hq]; linarith
  obtain ⟨M, hM⟩ := exists_M (Fintype.card ι) hq0 hq1
  -- limits of the frequencies that stay bounded
  set β : (ι → Fin (2 * M + 1)) → ℝ := fun f =>
    if hf : ∃ b, Tendsto (fun a => ∑ k, (mode M f k : ℝ) * u a k) F (𝓝 b)
    then Classical.choose hf else 0 with hβ
  set B := ∑ f, |β f| with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set r := min ρ (1 / (2 * π * (B + 1))) with hr
  have hr0 : 0 < r := lt_min hρ (by have := pi_pos; positivity)
  set f0 : ι → Fin (2 * M + 1) := fun _ => ⟨M, by omega⟩ with hf0
  have hmode0 : ∀ k, mode M f0 k = 0 := by intro k; simp [mode, hf0]
  have hlim : ∀ f : ι → Fin (2 * M + 1), ∃ L : ℝ, 0 ≤ L ∧ (f = f0 → L = r) ∧
      Tendsto (fun a => ∫ τ in (0:ℝ)..r, cos (2 * π *
        (τ * (∑ k, (mode M f k : ℝ) * u a k) - ∑ k, (mode M f k : ℝ) * z a k))) F (𝓝 L) := by
    intro f
    by_cases hf : f = f0
    · subst hf
      refine ⟨r, hr0.le, fun _ => rfl, ?_⟩
      have : (fun a => ∫ τ in (0:ℝ)..r, cos (2 * π *
          (τ * (∑ k, (mode M f0 k : ℝ) * u a k) - ∑ k, (mode M f0 k : ℝ) * z a k)))
          = fun _ => r := by
        funext a
        simp [hmode0]
      rw [this]
      exact tendsto_const_nhds
    · rcases h (mode M f) with hdiv | ⟨⟨b, hb⟩, hz⟩
      · exact ⟨0, le_rfl, fun h' => absurd h' hf, integral_tendsto_zero r hdiv⟩
      · refine ⟨∫ τ in (0:ℝ)..r, cos (2 * π * (τ * b - 0)), ?_, fun h' => absurd h' hf,
          integral_tendsto_conv r b hb hz⟩
        apply intervalIntegral.integral_nonneg hr0.le
        intro τ hτ
        have hex : ∃ b', Tendsto (fun a => ∑ k, (mode M f k : ℝ) * u a k) F (𝓝 b') := ⟨b, hb⟩
        have hβb : β f = b := by
          simp only [hβ, dif_pos hex]
          exact tendsto_nhds_unique (Classical.choose_spec hex) hb
        have hbB : |b| ≤ B := by
          rw [← hβb]
          exact Finset.single_le_sum (f := fun f => |β f|) (fun _ _ => abs_nonneg _)
            (Finset.mem_univ f)
        have := half_le_cos hτ.1 (le_trans hτ.2 (min_le_right _ _)) hbB
        linarith
  choose L hL0 hLr hLt using hlim
  have htot : Tendsto (fun a => ∫ τ in (0:ℝ)..r, kernel M (fun k => τ * u a k - z a k)) F
      (𝓝 (∑ f, wt M f * L f)) := by
    have he : (fun a => ∫ τ in (0:ℝ)..r, kernel M (fun k => τ * u a k - z a k))
        = fun a => ∑ f : ι → Fin (2 * M + 1), wt M f * ∫ τ in (0:ℝ)..r, cos (2 * π *
          (τ * (∑ k, (mode M f k : ℝ) * u a k) - ∑ k, (mode M f k : ℝ) * z a k)) := by
      funext a
      simp_rw [kernel_expand]
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun f _ => ?_
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun τ _ => ?_
        have : (∑ k, (mode M f k : ℝ) * (τ * u a k - z a k))
            = τ * (∑ k, (mode M f k : ℝ) * u a k) - ∑ k, (mode M f k : ℝ) * z a k := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun k _ => by ring
        simp only [this]
      · intro f _
        apply Continuous.intervalIntegrable
        fun_prop
    rw [he]
    exact tendsto_finsetSum _ fun f _ => (hLt f).const_mul _
  have hbig : r * q ^ M < ∑ f, wt M f * L f := by
    have h1 : wt M f0 * L f0 ≤ ∑ f, wt M f * L f :=
      Finset.single_le_sum (f := fun f => wt M f * L f)
        (fun f _ => mul_nonneg (Finset.prod_nonneg fun _ _ => coef_nonneg _ _) (hL0 f))
        (Finset.mem_univ f0)
    have h2 : (1 / (2 * (M : ℝ) + 1)) ^ Fintype.card ι ≤ wt M f0 := by
      have hc : 1 / (2 * (M : ℝ) + 1) ≤ coef M M := by
        unfold coef
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        have := Nat.four_pow_le_two_mul_add_one_mul_central_binom M
        rw [mul_comm]
        exact_mod_cast this
      have : wt M f0 = coef M M ^ Fintype.card ι := by
        simp [wt, hf0]
      rw [this]
      exact pow_le_pow_left₀ (by positivity) hc _
    rw [hLr f0 rfl] at h1
    refine lt_of_lt_of_le ?_ h1
    rw [mul_comm (wt M f0)]
    exact mul_lt_mul_of_pos_left (lt_of_lt_of_le hM h2) hr0
  filter_upwards [htot.eventually_const_lt hbig] with a ha
  by_contra hcon
  push Not at hcon
  have hle : ∀ τ ∈ Set.Icc (0:ℝ) r, kernel M (fun k => τ * u a k - z a k) ≤ q ^ M := by
    intro τ hτ
    obtain ⟨k, hk⟩ := hcon τ hτ.1 (le_trans hτ.2 (min_le_left _ _))
    exact kernel_le M _ hε'0.le k (lt_of_le_of_lt (min_le_left _ _) hk)
  have hint : (∫ τ in (0:ℝ)..r, kernel M (fun k => τ * u a k - z a k)) ≤ r * q ^ M := by
    have := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hr0.le
      (f := fun τ => kernel M (fun k => τ * u a k - z a k)) (g := fun _ => q ^ M)
      (by apply Continuous.intervalIntegrable; unfold kernel; fun_prop)
      _root_.intervalIntegrable_const hle
    simpa using this
  exact absurd ha (not_lt.2 hint)

/-! ## Linear algebra: a vector in a subspace avoiding finitely many coordinate hyperplanes -/

omit [Fintype ι] in
lemma exists_generic (V : Submodule ℝ (ι → ℝ)) (T : Finset ι)
    (h : ∀ k ∈ T, ∃ e ∈ V, e k ≠ 0) : ∃ e ∈ V, ∀ k ∈ T, e k ≠ 0 := by
  classical
  induction T using Finset.induction with
  | empty => exact ⟨0, V.zero_mem, by simp⟩
  | insert k T _ ih =>
    obtain ⟨e, heV, he⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    obtain ⟨e', he'V, he'⟩ := h k (Finset.mem_insert_self _ _)
    obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset
      ((insert k T).image fun i => -(e i) / e' i)
    refine ⟨e + s • e', V.add_mem heV (V.smul_mem s he'V), fun i hi => ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hz : e' i = 0
    · rcases Finset.mem_insert.1 hi with rfl | hiT
      · exact absurd hz he'
      · simpa [hz] using he i hiT
    · intro h0
      apply hs
      refine Finset.mem_image.2 ⟨i, hi, ?_⟩
      rw [div_eq_iff hz]; linarith

/-! ## Theorem C -/

lemma dichotomy {α : Type*} (F : Ultrafilter α) (g : α → ℝ) :
    Tendsto (fun a => |g a|) F atTop ∨ ∃ β, Tendsto g F (𝓝 β) := by
  by_cases h : ∃ C : ℝ, ∀ᶠ a in (F : Filter α), |g a| ≤ C
  · obtain ⟨C, hC⟩ := h
    right
    have hmem : ((F.map g : Ultrafilter ℝ) : Filter ℝ) ≤ 𝓟 (Set.Icc (-C) C) := by
      rw [le_principal_iff]
      show ∀ᶠ a in (F : Filter α), g a ∈ Set.Icc (-C) C
      filter_upwards [hC] with a ha
      exact abs_le.1 ha
    obtain ⟨β, _, hβ⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds (F.map g) hmem
    exact ⟨β, hβ⟩
  · left
    rw [tendsto_atTop]
    intro C
    have : ¬ ∀ᶠ a in (F : Filter α), |g a| ≤ C := fun h' => h ⟨C, h'⟩
    rw [← Ultrafilter.eventually_not] at this
    filter_upwards [this] with a ha
    exact (not_le.1 ha).le

/-- **Theorem C** (here `d = e + 1`). -/
theorem theoremC (e N : ℕ) {l l' : ℝ} (hl : 0 < l) (hll : l < l')
    (hyp : ∀ w : Fin e → ℝ, (∀ i, 1 ≤ w i) → Covered N l' w) :
    ∃ R : ℝ, ∀ z : Fin (e + 1) → ℝ, (∀ i, 1 ≤ z i) → (∃ i, R < z i) → Covered N l z := by
  classical
  by_contra hcon
  push Not at hcon
  set S : Set (Fin (e + 1) → ℝ) := {z | (∀ i, 1 ≤ z i) ∧ ¬ Covered N l z} with hS
  set G : Filter (Fin (e + 1) → ℝ) := comap (fun z => ∑ i, z i) atTop ⊓ 𝓟 S with hG
  have hGne : G.NeBot := by
    rw [hG, inf_principal_neBot_iff]
    intro s hs
    obtain ⟨t, ht, hts⟩ := mem_comap.1 hs
    obtain ⟨R, hR⟩ := mem_atTop_sets.1 ht
    obtain ⟨z, hz1, ⟨i, hi⟩, hbad⟩ := hcon R
    refine ⟨z, hts (hR _ ?_), hz1, hbad⟩
    exact le_trans hi.le (Finset.single_le_sum (f := z)
      (fun j _ => le_trans zero_le_one (hz1 j)) (Finset.mem_univ i))
  set F : Ultrafilter (Fin (e + 1) → ℝ) := Ultrafilter.of G with hF
  have hFG : (F : Filter (Fin (e + 1) → ℝ)) ≤ G := Ultrafilter.of_le G
  have hFS : ∀ᶠ z in (F : Filter (Fin (e + 1) → ℝ)), z ∈ S :=
    le_principal_iff.1 (le_trans hFG inf_le_right)
  have hFsum : Tendsto (fun z : Fin (e + 1) → ℝ => ∑ i, z i) F atTop :=
    tendsto_iff_comap.2 (le_trans hFG inf_le_left)
  set u : (Fin (e + 1) → ℝ) → Fin (e + 2) → ℝ := fun z => Fin.cons 1 z with hu
  have hu1 : ∀ᶠ z in (F : Filter (Fin (e + 1) → ℝ)), ∀ k, 1 ≤ u z k := by
    filter_upwards [hFS] with z hz k
    refine Fin.cases ?_ (fun i => ?_) k
    · simp [hu]
    · simpa [hu] using hz.1 i
  -- the space of relations with finite limit, and the limit functional
  let W : Submodule ℝ (Fin (e + 2) → ℝ) :=
    { carrier := {w | ∃ β, Tendsto (fun z => ∑ k, w k * u z k) F (𝓝 β)}
      add_mem' := by
        rintro a b ⟨x, hx⟩ ⟨y, hy⟩
        refine ⟨x + y, (hx.add hy).congr fun z => ?_⟩
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by simp [add_mul]
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro c a ⟨x, hx⟩
        refine ⟨c * x, (hx.const_mul c).congr fun z => ?_⟩
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by simp [mul_assoc] }
  have hW : ∀ w : W, ∃ β, Tendsto (fun z => ∑ k, (w : Fin (e + 2) → ℝ) k * u z k) F (𝓝 β) :=
    fun w => w.2
  choose bf hbf using hW
  let beta : W →ₗ[ℝ] ℝ :=
    { toFun := bf
      map_add' := by
        intro a b
        refine tendsto_nhds_unique (hbf (a + b)) (((hbf a).add (hbf b)).congr fun z => ?_)
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by simp [add_mul]
      map_smul' := by
        intro c a
        refine tendsto_nhds_unique (hbf (c • a)) (((hbf a).const_mul c).congr fun z => ?_)
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by simp [mul_assoc] }
  obtain ⟨φ, hφ⟩ := LinearMap.exists_extend beta
  set c : Fin (e + 2) → ℝ := fun k => φ (Pi.single k 1) with hc
  have hsum : ∀ (ψ : (Fin (e + 2) → ℝ) →ₗ[ℝ] ℝ) (w : Fin (e + 2) → ℝ),
      ∑ k, w k * ψ (Pi.single k 1) = ψ w := by
    intro ψ w
    conv_rhs => rw [pi_eq_sum_univ' w]
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul]
  have hcW : ∀ w (hw : w ∈ W), ∑ k, w k * c k = beta ⟨w, hw⟩ := by
    intro w hw
    rw [hsum φ w, ← hφ]
    rfl
  -- the direction space of the affine space
  let V : Submodule ℝ (Fin (e + 2) → ℝ) :=
    { carrier := {v | ∀ w ∈ W, ∑ k, w k * v k = 0}
      add_mem' := by
        intro a b ha hb w hw
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ha w hw, hb w hw, add_zero]
      zero_mem' := by intro w _; simp
      smul_mem' := by
        intro s a ha w hw
        have : ∑ k, w k * (s • a) k = s * ∑ k, w k * a k := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by simp; ring
        rw [this, ha w hw, mul_zero] }
  have hsingle : ∀ (k : Fin (e + 2)) (x : Fin (e + 2) → ℝ),
      ∑ i, (Pi.single k (1:ℝ) : Fin (e + 2) → ℝ) i * x i = x k := by
    intro k x
    simp [Pi.single_apply]
  set T : Finset (Fin (e + 2)) := Finset.univ.filter fun k => Pi.single k (1:ℝ) ∉ W with hT
  have hTne : T.Nonempty := by
    by_contra hempty
    have hall : ∀ k, Pi.single k (1:ℝ) ∈ W := by
      intro k
      by_contra hk
      exact hempty ⟨k, by simp [hT, hk]⟩
    have hone : (fun _ => (1:ℝ)) ∈ W := by
      have : (fun _ => (1:ℝ)) = ∑ k : Fin (e + 2), Pi.single k (1:ℝ) :=
        (Finset.univ_sum_single (fun _ : Fin (e + 2) => (1:ℝ))).symm
      rw [this]
      exact W.sum_mem fun k _ => hall k
    obtain ⟨β, hβ⟩ := hone
    have hdiv : Tendsto (fun z => ∑ k, (1:ℝ) * u z k) F atTop := by
      have he : (fun z => ∑ k, (1:ℝ) * u z k) = fun z => 1 + ∑ i, z i := by
        funext z
        simp [hu, Fin.sum_cons]
      rw [he]
      exact tendsto_atTop_add_const_left _ 1 hFsum
    exact not_tendsto_atTop_of_tendsto_nhds hβ hdiv
  have hgen : ∃ v ∈ V, ∀ k ∈ T, v k ≠ 0 := by
    apply exists_generic
    intro k hk
    have hkW : Pi.single k (1:ℝ) ∉ W := (Finset.mem_filter.1 hk).2
    obtain ⟨ψ, hψk, hψW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hkW inferInstance
    refine ⟨fun i => ψ (Pi.single i 1), ?_, hψk⟩
    intro w hw
    rw [hsum ψ w]
    have : ψ w ∈ W.map ψ := Submodule.mem_map_of_mem hw
    rwa [hψW, Submodule.mem_bot] at this
  obtain ⟨v, hvV, hv⟩ := hgen
  -- move along `v` until the smallest fast coordinate has modulus exactly `1`
  set g : ℝ → ℝ := fun t => T.inf' hTne fun k => |c k + t * v k| with hg
  have hgc : Continuous g := by
    apply Continuous.finset_inf'_apply
    intro k _
    fun_prop
  obtain ⟨k0, hk0⟩ := hTne
  set t0 := -(c k0) / v k0 with ht0
  have hg0 : g t0 ≤ 1 := by
    refine le_trans (Finset.inf'_le _ hk0) ?_
    have : c k0 + t0 * v k0 = 0 := by
      rw [ht0, div_mul_cancel₀ _ (hv k0 hk0)]; ring
    simp [this]
  set t1 := |t0| + ∑ k ∈ T, (1 + |c k|) / |v k| with ht1
  have ht01 : t0 ≤ t1 := by
    have : 0 ≤ ∑ k ∈ T, (1 + |c k|) / |v k| :=
      Finset.sum_nonneg fun k _ => by positivity
    have := le_abs_self t0
    rw [ht1]; linarith
  have hg1 : 1 ≤ g t1 := by
    refine Finset.le_inf' _ _ fun k hk => ?_
    have hvk : 0 < |v k| := abs_pos.2 (hv k hk)
    have h1 : (1 + |c k|) / |v k| ≤ t1 := by
      have := Finset.single_le_sum (f := fun k => (1 + |c k|) / |v k|)
        (fun k _ => by positivity) hk
      have := abs_nonneg t0
      rw [ht1]; linarith
    rw [div_le_iff₀ hvk] at h1
    have h2 : |t1 * v k| - |c k| ≤ |c k + t1 * v k| := by
      have := abs_sub_abs_le_abs_add (t1 * v k) (c k)
      rwa [add_comm (t1 * v k)] at this
    have h3 : t1 * |v k| ≤ |t1 * v k| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)
    linarith
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc ht01 hgc.continuousOn ⟨hg0, hg1⟩
  set c' : Fin (e + 2) → ℝ := fun k => c k + t * v k with hc'
  have hc'W : ∀ w (hw : w ∈ W), ∑ k, w k * c' k = beta ⟨w, hw⟩ := by
    intro w hw
    have : ∑ k, w k * c' k = (∑ k, w k * c k) + t * ∑ k, w k * v k := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by simp only [hc']; ring
    rw [this, hvV w hw, mul_zero, add_zero, hcW w hw]
  have hslow : ∀ k, Pi.single k (1:ℝ) ∈ W → Tendsto (fun z => u z k) F (𝓝 (c' k)) := by
    intro k hk
    have h1 := hbf ⟨_, hk⟩
    have h2 : bf ⟨_, hk⟩ = c' k := by
      have := hc'W _ hk
      rw [hsingle] at this
      exact this.symm
    rw [h2] at h1
    exact h1.congr fun z => hsingle k (u z)
  have hge : ∀ k, 1 ≤ |c' k| := by
    intro k
    by_cases hk : Pi.single k (1:ℝ) ∈ W
    · have : 1 ≤ c' k := ge_of_tendsto (hslow k hk) (hu1.mono fun z hz => hz k)
      exact le_trans this (le_abs_self _)
    · have hkT : k ∈ T := by simp [hT, hk]
      rw [← ht]
      exact Finset.inf'_le _ hkT
  have h0W : Pi.single (0 : Fin (e + 2)) (1:ℝ) ∈ W := by
    refine ⟨1, tendsto_const_nhds.congr fun z => ?_⟩
    rw [hsingle]
    simp [hu]
  have hc0 : c' 0 = 1 := by
    refine tendsto_nhds_unique (hslow 0 h0W) (tendsto_const_nhds.congr fun z => ?_)
    simp [hu]
  obtain ⟨k1, hk1T, hk1⟩ := Finset.exists_mem_eq_inf' (s := T) ⟨k0, hk0⟩ fun k => |c k + t * v k|
  have hk1one : |c' k1| = 1 := by
    rw [← ht]; exact hk1.symm
  have hk10 : k1 ≠ 0 := by
    rintro rfl
    exact (Finset.mem_filter.1 hk1T).2 h0W
  obtain ⟨j, hj⟩ := Fin.exists_succ_eq.2 hk10
  -- apply the lower-dimensional hypothesis
  obtain ⟨lam, hlam, hlamw⟩ := hyp (fun i => |c' (j.succAbove i).succ|) fun i => hge _
  have hl' : 0 < l' := lt_trans hl hll
  obtain ⟨m0, hm0N, hm01, hm02⟩ := hlam
  have hlamK : lam ∈ K l' := ⟨m0, hm01, hm02⟩
  have hlam0 : 0 ≤ lam := by
    have : (0:ℝ) ≤ m0 := Nat.cast_nonneg _
    linarith
  have hy : ∀ k, l' ≤ nd (lam * c' k) := by
    intro k
    refine Fin.cases ?_ (fun i => ?_) k
    · rw [hc0, mul_one]; exact le_nd_of_mem_K hl' hlamK
    · rcases Fin.eq_self_or_eq_succAbove j i with h | ⟨i', h⟩
      · have habs : |c' i.succ| = 1 := by rw [h, hj]; exact hk1one
        rcases (abs_eq zero_le_one).1 habs with h1 | h1
        · rw [h1, mul_one]; exact le_nd_of_mem_K hl' hlamK
        · rw [h1, mul_neg_one, nd_neg]; exact le_nd_of_mem_K hl' hlamK
      · have h1 := le_nd_of_mem_K hl' (hlamw i')
        simp only at h1
        rw [h]
        rcases abs_cases (c' (j.succAbove i').succ) with ⟨ha, _⟩ | ⟨ha, _⟩
        · rwa [ha] at h1
        · rwa [ha, mul_neg, nd_neg] at h1
  -- Kronecker–Weyl
  set Z : (Fin (e + 1) → ℝ) → Fin (e + 2) → ℝ := fun z k => lam * c' k - lam * u z k with hZ
  have hKW : ∀ m : Fin (e + 2) → ℤ,
      Tendsto (fun a => |∑ k, (m k : ℝ) * u a k|) F atTop ∨
      ((∃ β, Tendsto (fun a => ∑ k, (m k : ℝ) * u a k) F (𝓝 β)) ∧
        Tendsto (fun a => ∑ k, (m k : ℝ) * Z a k) F (𝓝 0)) := by
    intro m
    rcases dichotomy F (fun a => ∑ k, (m k : ℝ) * u a k) with h | ⟨β, hβ⟩
    · exact Or.inl h
    · refine Or.inr ⟨⟨β, hβ⟩, ?_⟩
      have hmW : (fun k => (m k : ℝ)) ∈ W := ⟨β, hβ⟩
      have hbeta : beta ⟨_, hmW⟩ = β := tendsto_nhds_unique (hbf ⟨_, hmW⟩) hβ
      have he : (fun a => ∑ k, (m k : ℝ) * Z a k)
          = fun a => lam * β - lam * ∑ k, (m k : ℝ) * u a k := by
        funext a
        have h1 := hc'W _ hmW
        rw [hbeta] at h1
        rw [← h1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => by simp only [hZ]; ring
      rw [he]
      have := (hβ.const_mul lam).const_sub (lam * β)
      simpa using this
  have hev := short_segment u Z hKW (ε := l' - l) (ρ := l' - l) (by linarith) (by linarith)
  obtain ⟨z, ⟨τ, hτ0, hτ1, hτ⟩, hzS⟩ := (hev.and hFS).exists
  apply hzS.2
  have hnd : ∀ k, l ≤ nd ((lam + τ) * u z k) := by
    intro k
    have h1 := nd_le_add ((lam + τ) * u z k) (lam * c' k)
    have h2 : (lam + τ) * u z k - lam * c' k = τ * u z k - Z z k := by
      simp only [hZ]; ring
    rw [h2] at h1
    have := hτ k
    have := hy k
    linarith
  refine ⟨lam + τ, ⟨m0, hm0N, by linarith, by linarith⟩, fun i => ?_⟩
  have hzi : u z i.succ = z i := by simp [hu]
  have := hnd i.succ
  rw [hzi] at this
  exact mem_K_of_le_nd (mul_nonneg (by linarith) (le_trans zero_le_one (hzS.1 i))) this

/-! ## Corollaries -/

lemma delta_pos (d : ℕ) : 0 < delta d := by unfold delta; positivity

lemma delta_succ_lt (d : ℕ) : delta (d + 1) < delta d := by
  unfold delta
  apply one_div_lt_one_div_of_lt (by positivity)
  push_cast; linarith

/-- If `N_{d-1} = N < ∞` then `[1,∞)^d` is covered at infinity in `N` rounds at level `δ_d`
(here `d = e + 1`). -/
theorem coveringAtInfinity_of_riffordN (e N : ℕ) (hN : riffordN e = (N : ℕ∞)) :
    ∃ R : ℝ, ∀ z : Fin (e + 1) → ℝ, (∀ i, 1 ≤ z i) → (∃ i, R < z i) →
      Covered N (delta (e + 1)) z := by
  have hne : ((fun n : ℕ => (n : ℕ∞)) '' admissible e).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro h
    unfold riffordN at hN
    rw [h] at hN
    simp at hN
  have hmem := csInf_mem hne
  rw [← riffordN, hN] at hmem
  obtain ⟨n, hn, hnN⟩ := hmem
  have : n = N := by simpa using hnN
  subst this
  exact theoremC e n (delta_pos _) (delta_succ_lt e) hn.2

/-- The same as "outside a compact set" (Rifford's meaning of "at infinity"). -/
theorem coveringAtInfinity_compact (e N : ℕ) (hN : riffordN e = (N : ℕ∞)) :
    ∃ C : Set (Fin (e + 1) → ℝ), IsCompact C ∧
      ∀ z, (∀ i, 1 ≤ z i) → z ∉ C → Covered N (delta (e + 1)) z := by
  obtain ⟨R, hR⟩ := coveringAtInfinity_of_riffordN e N hN
  refine ⟨Set.Icc (fun _ => 1) (fun _ => R), isCompact_Icc, fun z hz hzC => hR z hz ?_⟩
  by_contra h
  push Not at h
  exact hzC ⟨hz, h⟩

/-! ## Sanity checks: the hypothesis is satisfiable, an unconditional instance -/

lemma covered_one (w : Fin 1 → ℝ) (hw : ∀ i, 1 ≤ w i) : Covered 1 (delta 1) w := by
  have hδ : delta 1 = 1 / 3 := by unfold delta; norm_num
  rw [hδ]
  have hx : 1 ≤ w 0 := hw 0
  have hx0 : 0 < w 0 := by linarith
  have key : ∀ t : ℝ, 1 / 3 ≤ t → t ≤ 2 / 3 → t * w 0 ∈ K (1 / 3) →
      Covered 1 (1 / 3) w := by
    intro t h1 h2 h3
    refine ⟨t, ⟨0, by norm_num, by push_cast; linarith, by push_cast; linarith⟩, fun i => ?_⟩
    rw [Subsingleton.elim i 0]; exact h3
  have mk : ∀ y : ℝ, w 0 / 3 ≤ y → y ≤ 2 * w 0 / 3 → y ∈ K (1 / 3) → Covered 1 (1 / 3) w := by
    intro y h1 h2 h3
    refine key (y / w 0) ?_ ?_ ?_
    · rw [le_div_iff₀ hx0]; linarith
    · rw [div_le_iff₀ hx0]; linarith
    · rwa [div_mul_cancel₀ _ hx0.ne']
  by_cases h2 : w 0 ≤ 2
  · exact mk (2 / 3) (by linarith) (by linarith) ⟨0, by norm_num, by norm_num⟩
  by_cases h4 : w 0 ≤ 4
  · exact mk (4 / 3) (by linarith) (by linarith) ⟨1, by norm_num, by norm_num⟩
  have hnn : 0 ≤ w 0 / 3 - 1 / 3 := by linarith
  have c1 := Nat.le_ceil (w 0 / 3 - 1 / 3)
  have c2 := Nat.ceil_lt_add_one hnn
  refine mk (⌈w 0 / 3 - 1 / 3⌉₊ + 1 / 3) (by linarith) (by linarith)
    ⟨⌈w 0 / 3 - 1 / 3⌉₊, le_rfl, by linarith⟩

/-- `N_1 = 1`. -/
theorem riffordN_one : riffordN 1 = 1 := by
  have h1 : 1 ∈ admissible 1 := ⟨le_rfl, covered_one⟩
  unfold riffordN
  apply le_antisymm
  · exact sInf_le ⟨1, h1, rfl⟩
  · apply le_sInf
    rintro _ ⟨n, hn, rfl⟩
    show (1 : ℕ∞) ≤ (n : ℕ∞)
    exact_mod_cast hn.1

/-- Unconditional instance `d = 2`. -/
theorem coveringAtInfinity_two :
    ∃ R : ℝ, ∀ z : Fin 2 → ℝ, (∀ i, 1 ≤ z i) → (∃ i, R < z i) → Covered 1 (1 / 4) z := by
  have h := coveringAtInfinity_of_riffordN 1 1 (by rw [riffordN_one]; rfl)
  have e : delta (1 + 1) = 1 / 4 := by unfold delta; norm_num
  rwa [e] at h

/-- The domain of the conclusion of `coveringAtInfinity_two` is nonempty for every `R`. -/
example (R : ℝ) : ∃ z : Fin 2 → ℝ, (∀ i, 1 ≤ z i) ∧ ∃ i, R < z i :=
  ⟨fun _ => max 1 (R + 1), fun _ => le_max_left _ _, 0,
    lt_of_lt_of_le (by linarith) (le_max_right _ _)⟩

/-- `Covered` is not trivially true: nothing is covered in zero rounds. -/
example (z : Fin 2 → ℝ) : ¬ Covered 0 (1 / 4) z := by
  rintro ⟨t, ⟨k, hk, _⟩, _⟩
  exact Nat.not_lt_zero k hk

end CoveringAtInfinity

#print axioms CoveringAtInfinity.theoremC
#print axioms CoveringAtInfinity.coveringAtInfinity_of_riffordN
#print axioms CoveringAtInfinity.coveringAtInfinity_compact
#print axioms CoveringAtInfinity.riffordN_one
#print axioms CoveringAtInfinity.coveringAtInfinity_two
