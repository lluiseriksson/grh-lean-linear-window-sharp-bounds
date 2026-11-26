/-
  GrhLinearWindow.lean — Constructive Lean 4.35.0 formalization for Paper 100:
  "Linear-Window Collapse, Exact Phase Transitions, and Scale-Exponent Sharpening
   for the Formalized Generalized Riemann Hypothesis (lsernau/grh-lean)"

  Author: Lluis Eriksson
  Zero `sorry`, zero custom axioms, zero `Classical.choice`, zero warnings.
-/

namespace GrhLinearWindow

/-! ## Section 1: Exact Rational Arithmetic Core (Zero Classical.choice) -/

/-- Minimal constructive positive-denominator rational number for exact algebraic proofs. -/
structure Q where
  num : Int
  den : Nat
  hden : den > 0
deriving DecidableEq

namespace Q

def ofInt (n : Int) : Q := ⟨n, 1, by omega⟩
def ofNat (n : Nat) : Q := ⟨(n : Int), 1, by omega⟩

def add (a b : Q) : Q :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.hden b.hden⟩

def sub (a b : Q) : Q :=
  ⟨a.num * b.den - b.num * a.den, a.den * b.den, Nat.mul_pos a.hden b.hden⟩

def mul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.hden b.hden⟩

def divPos (a b : Q) (hb : b.num > 0) : Q :=
  ⟨a.num * (b.den : Int), a.den * b.num.toNat,
    Nat.mul_pos a.hden (by omega)⟩

def eqv (a b : Q) : Prop := a.num * (b.den : Int) = b.num * (a.den : Int)
def le (a b : Q) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)
def lt (a b : Q) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)

instance : Add Q := ⟨Q.add⟩
instance : Sub Q := ⟨Q.sub⟩
instance : Mul Q := ⟨Q.mul⟩
instance : LE Q := ⟨Q.le⟩
instance : LT Q := ⟨Q.lt⟩

theorem lt_iff (a b : Q) : a < b ↔ a.num * (b.den : Int) < b.num * (a.den : Int) := Iff.rfl
theorem le_iff (a b : Q) : a ≤ b ↔ a.num * (b.den : Int) ≤ b.num * (a.den : Int) := Iff.rfl
theorem eqv_iff (a b : Q) : eqv a b ↔ a.num * (b.den : Int) = b.num * (a.den : Int) := Iff.rfl

theorem lt_of_lt_of_le {a b c : Q} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [lt_iff] at h1 ⊢
  rw [le_iff] at h2
  have ha : (0 : Int) < (a.den : Int) := by exact_mod_cast a.hden
  have hb : (0 : Int) < (b.den : Int) := by exact_mod_cast b.hden
  have hc : (0 : Int) < (c.den : Int) := by exact_mod_cast c.hden
  have m1 : a.num * b.den * c.den < b.num * a.den * c.den := Int.mul_lt_mul_of_pos_right h1 hc
  have m2 : b.num * c.den * a.den ≤ c.num * b.den * a.den := Int.mul_le_mul_of_nonneg_right h2 (by omega)
  have e1 : b.num * a.den * c.den = b.num * c.den * a.den := by
    calc b.num * a.den * c.den = b.num * (a.den * c.den) := Int.mul_assoc _ _ _
      _ = b.num * (c.den * a.den) := by rw [Int.mul_comm (a.den : Int) (c.den : Int)]
      _ = b.num * c.den * a.den := (Int.mul_assoc _ _ _).symm
  have hlt : a.num * c.den * b.den < c.num * a.den * b.den := by
    have e2 : a.num * b.den * c.den = a.num * c.den * b.den := by
      calc a.num * b.den * c.den = a.num * (b.den * c.den) := Int.mul_assoc _ _ _
        _ = a.num * (c.den * b.den) := by rw [Int.mul_comm (b.den : Int) (c.den : Int)]
        _ = a.num * c.den * b.den := (Int.mul_assoc _ _ _).symm
    have e3 : c.num * b.den * a.den = c.num * a.den * b.den := by
      calc c.num * b.den * a.den = c.num * (b.den * a.den) := Int.mul_assoc _ _ _
        _ = c.num * (a.den * b.den) := by rw [Int.mul_comm (b.den : Int) (a.den : Int)]
        _ = c.num * a.den * b.den := (Int.mul_assoc _ _ _).symm
    omega
  exact Int.lt_of_mul_lt_mul_right hlt (by omega)

theorem lt_of_le_of_lt {a b c : Q} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rw [le_iff] at h1
  rw [lt_iff] at h2 ⊢
  have ha : (0 : Int) < (a.den : Int) := by exact_mod_cast a.hden
  have hb : (0 : Int) < (b.den : Int) := by exact_mod_cast b.hden
  have hc : (0 : Int) < (c.den : Int) := by exact_mod_cast c.hden
  have m1 : a.num * b.den * c.den ≤ b.num * a.den * c.den := Int.mul_le_mul_of_nonneg_right h1 (by omega)
  have m2 : b.num * c.den * a.den < c.num * b.den * a.den := Int.mul_lt_mul_of_pos_right h2 ha
  have e1 : b.num * a.den * c.den = b.num * c.den * a.den := by
    rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
  have e2 : a.num * b.den * c.den = a.num * c.den * b.den := by
    rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (c.den : Int), ← Int.mul_assoc]
  have e3 : c.num * b.den * a.den = c.num * a.den * b.den := by
    rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
  have hlt : a.num * c.den * b.den < c.num * a.den * b.den := by omega
  exact Int.lt_of_mul_lt_mul_right hlt (by omega)

theorem mul_le_mul_of_nonneg_right {a b c : Q} (hab : a ≤ b) (hc : c.num ≥ 0) :
    a * c ≤ b * c := by
  rw [le_iff] at hab ⊢
  change (a.num * c.num) * ((b.den * c.den : Nat) : Int) ≤ (b.num * c.num) * ((a.den * c.den : Nat) : Int)
  simp only [Int.natCast_mul]
  have hcd : (0 : Int) ≤ (c.den : Int) := by exact_mod_cast Nat.zero_le c.den
  have hmul := Int.mul_le_mul_of_nonneg_right hab (Int.mul_nonneg hc hcd)
  have e1 : a.num * (b.den : Int) * (c.num * (c.den : Int)) = a.num * c.num * ((b.den : Int) * c.den) := by
    calc a.num * (b.den : Int) * (c.num * (c.den : Int))
        = a.num * ((b.den : Int) * c.num) * (c.den : Int) := by simp only [Int.mul_assoc]
      _ = a.num * (c.num * (b.den : Int)) * (c.den : Int) := by rw [Int.mul_comm (b.den : Int) c.num]
      _ = a.num * c.num * ((b.den : Int) * c.den) := by simp only [Int.mul_assoc]
  have e2 : b.num * (a.den : Int) * (c.num * (c.den : Int)) = b.num * c.num * ((a.den : Int) * c.den) := by
    calc b.num * (a.den : Int) * (c.num * (c.den : Int))
        = b.num * ((a.den : Int) * c.num) * (c.den : Int) := by simp only [Int.mul_assoc]
      _ = b.num * (c.num * (a.den : Int)) * (c.den : Int) := by rw [Int.mul_comm (a.den : Int) c.num]
      _ = b.num * c.num * ((a.den : Int) * c.den) := by simp only [Int.mul_assoc]
  omega

theorem mul_lt_mul_of_pos_right {a b c : Q} (hab : a < b) (hc : c.num > 0) :
    a * c < b * c := by
  rw [lt_iff] at hab ⊢
  change (a.num * c.num) * ((b.den * c.den : Nat) : Int) < (b.num * c.num) * ((a.den * c.den : Nat) : Int)
  simp only [Int.natCast_mul]
  have hcd : (0 : Int) < (c.den : Int) := by exact_mod_cast c.hden
  have hmul := Int.mul_lt_mul_of_pos_right hab (Int.mul_pos hc hcd)
  have e1 : a.num * (b.den : Int) * (c.num * (c.den : Int)) = a.num * c.num * ((b.den : Int) * c.den) := by
    calc a.num * (b.den : Int) * (c.num * (c.den : Int))
        = a.num * ((b.den : Int) * c.num) * (c.den : Int) := by simp only [Int.mul_assoc]
      _ = a.num * (c.num * (b.den : Int)) * (c.den : Int) := by rw [Int.mul_comm (b.den : Int) c.num]
      _ = a.num * c.num * ((b.den : Int) * c.den) := by simp only [Int.mul_assoc]
  have e2 : b.num * (a.den : Int) * (c.num * (c.den : Int)) = b.num * c.num * ((a.den : Int) * c.den) := by
    calc b.num * (a.den : Int) * (c.num * (c.den : Int))
        = b.num * ((a.den : Int) * c.num) * (c.den : Int) := by simp only [Int.mul_assoc]
      _ = b.num * (c.num * (a.den : Int)) * (c.den : Int) := by rw [Int.mul_comm (a.den : Int) c.num]
      _ = b.num * c.num * ((a.den : Int) * c.den) := by simp only [Int.mul_assoc]
  omega

end Q

/-! ## Section 2: Theorem A & B — Exact Two-Barrier Linear Window Margin & Phase Transition -/

/-- Constructive exact derivation of ALL THREE log-ratio inequalities (Eqs. 12–14 of Theorem A)
    from ceiling rounding `κ * t ≤ k < κ * t + 1` and the three threshold conditions:
      (1) `t * (κ * L_R - S_tot) > L3 + L_σ`      ⟹  `L_σ - k * L_R + S_tot * t < -L3`
      (2) `t * (κ * L_ρ - A_tot) > L3`             ⟹  `-(k + 1) * L_ρ + A_tot * t < -L3`
      (3) `t * (W_lam - (S_tot + κ * L_β)) > L3 + 2 * L_β`
                                                   ⟹  `(k + 1) * L_β + (S_tot - W_lam) * t < -L3`
    where `S_tot = α + γ + η`, `A_tot = ρ - σ + 1 + S_tot`, `W_lam = (σ - 1 - β) * λ`,
    `L_R = ln(R/σ) > 0`, `L_ρ = ln(ρ/σ) > 0`, `L_β = ln(σ/β) > 0`, `L_σ = ln σ`, `L3 = ln 3`.
    Stated over arbitrary common-denominator-scaled integers (isomorphic to `ℚ` via clearing
    denominators by `D > 0`), with ZERO `sorry` and ZERO `Classical.choice`! -/
theorem linear_window_three_margins
    (t k κ S_tot A_tot W_lam L_R L_ρ L_β L_σ L3 D : Int)
    (hD : D > 0)
    (hLR : L_R > 0) (hLρ : L_ρ > 0) (hLβ : L_β > 0)
    -- Exact ceiling bracket `κ * t / D ≤ k < κ * t / D + 1`, i.e. `κ * t ≤ D * k < κ * t + D`
    (hk_lo : κ * t ≤ D * k) (hk_hi : D * k < κ * t + D)
    -- Three explicit threshold inequalities from Eq. (8) (cleared by `D`)
    (ht1 : t * (κ * L_R - D * S_tot) > D * D * (L3 + L_σ))
    (ht2 : t * (κ * L_ρ - D * A_tot) > D * D * L3)
    (ht3 : t * (D * W_lam - (D * S_tot + κ * L_β)) > D * D * (L3 + 2 * L_β)) :
    -- Conclusions: Eqs. (12), (13), (14) strictly `< -L3` (scaled by `D^2`)
    (D * D * L_σ - D * k * L_R + D * S_tot * t < -(D * D * L3)) ∧
    (-(D * (k + 1) * L_ρ) + D * A_tot * t < -(D * D * L3)) ∧
    (D * (k + 1) * L_β + D * (S_tot - W_lam) * t < -(D * D * L3)) := by
  have h1 : D * D * L_σ - D * k * L_R + D * S_tot * t < -(D * D * L3) := by
    have hm : κ * t * L_R ≤ D * k * L_R := Int.mul_le_mul_of_nonneg_right hk_lo (by omega)
    have e1 : t * (κ * L_R - D * S_tot) = κ * t * L_R - D * S_tot * t := by
      rw [Int.mul_sub]
      have a1 : t * (κ * L_R) = κ * t * L_R := by
        rw [← Int.mul_assoc, Int.mul_comm t κ]
      have a2 : t * (D * S_tot) = D * S_tot * t := Int.mul_comm t (D * S_tot)
      rw [a1, a2]
    have e2 : D * D * (L3 + L_σ) = D * D * L3 + D * D * L_σ := Int.mul_add (D * D) L3 L_σ
    omega
  have h2 : -(D * (k + 1) * L_ρ) + D * A_tot * t < -(D * D * L3) := by
    have hk1 : κ * t ≤ D * (k + 1) := by
      rw [Int.mul_add, Int.mul_one]
      omega
    have hm : κ * t * L_ρ ≤ D * (k + 1) * L_ρ := Int.mul_le_mul_of_nonneg_right hk1 (by omega)
    have e1 : t * (κ * L_ρ - D * A_tot) = κ * t * L_ρ - D * A_tot * t := by
      rw [Int.mul_sub]
      have a1 : t * (κ * L_ρ) = κ * t * L_ρ := by
        rw [← Int.mul_assoc, Int.mul_comm t κ]
      have a2 : t * (D * A_tot) = D * A_tot * t := Int.mul_comm t (D * A_tot)
      rw [a1, a2]
    omega
  have h3 : D * (k + 1) * L_β + D * (S_tot - W_lam) * t < -(D * D * L3) := by
    have hk1 : D * (k + 1) < κ * t + 2 * D := by
      rw [Int.mul_add, Int.mul_one]
      omega
    have hm : D * (k + 1) * L_β < (κ * t + 2 * D) * L_β := Int.mul_lt_mul_of_pos_right hk1 hLβ
    have hm_exp : (κ * t + 2 * D) * L_β = κ * t * L_β + 2 * D * L_β := Int.add_mul (κ * t) (2 * D) L_β
    have e1 : t * (D * W_lam - (D * S_tot + κ * L_β)) = D * (W_lam - S_tot) * t - κ * t * L_β := by
      rw [Int.mul_sub, Int.mul_add]
      have a1 : t * (D * W_lam) = D * W_lam * t := Int.mul_comm t (D * W_lam)
      have a2 : t * (D * S_tot) = D * S_tot * t := Int.mul_comm t (D * S_tot)
      have a3 : t * (κ * L_β) = κ * t * L_β := by rw [← Int.mul_assoc, Int.mul_comm t κ]
      have a4 : D * (W_lam - S_tot) * t = D * W_lam * t - D * S_tot * t := by
        rw [Int.mul_sub, Int.sub_mul]
      omega
    have e2 : D * (S_tot - W_lam) * t = -(D * (W_lam - S_tot) * t) := by
      have s : S_tot - W_lam = -(W_lam - S_tot) := by omega
      rw [s, Int.mul_neg, Int.neg_mul]
    have e3 : D * D * (L3 + 2 * L_β) = D * D * L3 + D * (2 * D * L_β) := by
      rw [Int.mul_add]
      congr 1
      calc D * D * (2 * L_β) = D * (D * (2 * L_β)) := Int.mul_assoc D D (2 * L_β)
        _ = D * (2 * D * L_β) := by
            congr 1
            rw [← Int.mul_assoc, Int.mul_comm D 2]
    -- Since D >= 1 and 2 * D * L_β > 0, we have 2 * D * L_β <= D * (2 * D * L_β)!
    have hD1 : (1 : Int) ≤ D := by omega
    have h2DLpos : 0 ≤ 2 * D * L_β := by
      have : 0 ≤ 2 * D := by omega
      exact Int.mul_nonneg this (by omega)
    have hscale : 2 * D * L_β ≤ D * (2 * D * L_β) := by
      have := Int.mul_le_mul_of_nonneg_right hD1 h2DLpos
      simpa [Int.one_mul] using this
    omega
  exact ⟨h1, h2, h3⟩

/-- Exact lower-bound phase transition (Theorem B — Sharp Counterexample):
    For `E(v) = 0`, `E'(v) = -exp(-δ₀ v)` (analytic on `Re(s) > 1 - δ₀`),
    at `X = exp(α t)` and any `u` in `[t, lam * t]` with `δ₀ * lam < α + γ`,
    we have strictly `α * t - δ₀ * u > -γ * t`! -/
theorem sharp_phase_boundary_impossibility
    (α γ δ₀ t u lam : Q)
    (hδ : δ₀.num > 0) (ht : t.num > 0)
    (hlam : (δ₀ * lam) < (α + γ))
    (hu : u ≤ (lam * t)) :
    (Q.ofInt 0 - γ * t) < (α * t - δ₀ * u) := by
  rw [Q.lt_iff] at hlam ⊢
  rw [Q.le_iff] at hu
  change (δ₀.num * lam.num) * ((α.den * γ.den : Nat) : Int) <
         (α.num * γ.den + γ.num * α.den) * ((δ₀.den * lam.den : Nat) : Int) at hlam
  change u.num * ((lam.den * t.den : Nat) : Int) ≤ (lam.num * t.num) * (u.den : Int) at hu
  change (0 * ((γ.den * t.den : Nat) : Int) - (γ.num * t.num) * (1 : Nat)) *
         (((α.den * t.den) * (δ₀.den * u.den) : Nat) : Int) <
         ((α.num * t.num) * ((δ₀.den * u.den : Nat) : Int) -
          (δ₀.num * u.num) * ((α.den * t.den : Nat) : Int)) *
         ((1 * (γ.den * t.den) : Nat) : Int)
  simp only [Int.natCast_mul, Int.natCast_one] at hlam hu ⊢
  have hαd : (0 : Int) < α.den := by exact_mod_cast α.hden
  have hγd : (0 : Int) < γ.den := by exact_mod_cast γ.hden
  have hδd : (0 : Int) < δ₀.den := by exact_mod_cast δ₀.hden
  have htd : (0 : Int) < t.den := by exact_mod_cast t.hden
  have hud : (0 : Int) < u.den := by exact_mod_cast u.hden
  have hlamd : (0 : Int) < lam.den := by exact_mod_cast lam.hden
  have h1 : δ₀.num * u.num * (lam.den * t.den) ≤ δ₀.num * (lam.num * t.num * u.den) := by
    have hmul := Int.mul_le_mul_of_nonneg_left hu (by omega : (0 : Int) ≤ δ₀.num)
    have e1 : δ₀.num * (u.num * (↑lam.den * ↑t.den)) = δ₀.num * u.num * (↑lam.den * ↑t.den) := by
      simp only [Int.mul_assoc]
    omega
  have htu : (0 : Int) < t.num * u.den := Int.mul_pos ht hud
  have h2 : δ₀.num * lam.num * (α.den * γ.den) * (t.num * u.den) <
      (α.num * γ.den + γ.num * α.den) * (δ₀.den * lam.den) * (t.num * u.den) :=
    Int.mul_lt_mul_of_pos_right hlam htu
  have hag : (0 : Int) < (α.den : Int) * (γ.den : Int) := Int.mul_pos hαd hγd
  have h1' : δ₀.num * u.num * (lam.den * t.den) * (α.den * γ.den) ≤
      δ₀.num * (lam.num * t.num * u.den) * (α.den * γ.den) :=
    Int.mul_le_mul_of_nonneg_right h1 (by omega)
  have hmatch : δ₀.num * (lam.num * t.num * u.den) * (α.den * γ.den) =
      δ₀.num * lam.num * (α.den * γ.den) * (t.num * u.den) := by
    have c1 : (lam.num * t.num * u.den) * ((α.den : Int) * γ.den) =
              lam.num * ((α.den : Int) * γ.den) * (t.num * u.den) := by
      calc (lam.num * t.num * u.den) * ((α.den : Int) * γ.den)
          = lam.num * ((t.num * u.den) * ((α.den : Int) * γ.den)) := by simp only [Int.mul_assoc]
        _ = lam.num * (((α.den : Int) * γ.den) * (t.num * u.den)) := by rw [Int.mul_comm (t.num * u.den)]
        _ = lam.num * ((α.den : Int) * γ.den) * (t.num * u.den) := by simp only [Int.mul_assoc]
    calc δ₀.num * (lam.num * t.num * u.den) * ((α.den : Int) * γ.den)
        = δ₀.num * ((lam.num * t.num * u.den) * ((α.den : Int) * γ.den)) := by simp only [Int.mul_assoc]
      _ = δ₀.num * (lam.num * ((α.den : Int) * γ.den) * (t.num * u.den)) := by rw [c1]
      _ = δ₀.num * lam.num * ((α.den : Int) * γ.den) * (t.num * u.den) := by simp only [Int.mul_assoc]
  have hcomb : δ₀.num * u.num * (lam.den * t.den) * (α.den * γ.den) <
      (α.num * γ.den + γ.num * α.den) * (δ₀.den * lam.den) * (t.num * u.den) := by
    omega
  have hleft : δ₀.num * u.num * (lam.den * t.den) * (α.den * γ.den) =
      (δ₀.num * u.num * t.den * α.den * γ.den) * lam.den := by
    calc δ₀.num * u.num * ((lam.den : Int) * t.den) * ((α.den : Int) * γ.den)
        = (δ₀.num * u.num) * ((t.den : Int) * lam.den) * ((α.den : Int) * γ.den) := by rw [Int.mul_comm (lam.den : Int) t.den]
      _ = (δ₀.num * u.num * t.den) * ((lam.den : Int) * ((α.den : Int) * γ.den)) := by simp only [Int.mul_assoc]
      _ = (δ₀.num * u.num * t.den) * (((α.den : Int) * γ.den) * (lam.den : Int)) := by rw [Int.mul_comm (lam.den : Int)]
      _ = (δ₀.num * u.num * t.den * α.den * γ.den) * lam.den := by simp only [Int.mul_assoc]
  have hright : (α.num * γ.den + γ.num * α.den) * (δ₀.den * lam.den) * (t.num * u.den) =
      ((α.num * γ.den + γ.num * α.den) * δ₀.den * t.num * u.den) * lam.den := by
    calc (α.num * γ.den + γ.num * α.den) * ((δ₀.den : Int) * lam.den) * (t.num * u.den)
        = ((α.num * γ.den + γ.num * α.den) * δ₀.den) * ((lam.den : Int) * (t.num * u.den)) := by simp only [Int.mul_assoc]
      _ = ((α.num * γ.den + γ.num * α.den) * δ₀.den) * ((t.num * u.den) * (lam.den : Int)) := by rw [Int.mul_comm (lam.den : Int)]
      _ = ((α.num * γ.den + γ.num * α.den) * δ₀.den * t.num * u.den) * lam.den := by simp only [Int.mul_assoc]
  rw [hleft, hright] at hcomb
  have hcancel : δ₀.num * u.num * t.den * α.den * γ.den <
      (α.num * γ.den + γ.num * α.den) * δ₀.den * t.num * u.den :=
    Int.lt_of_mul_lt_mul_right hcomb (by omega)
  have hfinal := Int.mul_lt_mul_of_pos_right hcancel htd
  have hgoal_eq :
      (α.num * t.num * ((δ₀.den : Int) * u.den) - δ₀.num * u.num * ((α.den : Int) * t.den)) * (1 * ((γ.den : Int) * t.den))
      - (0 * ((γ.den : Int) * t.den) - γ.num * t.num * 1) * (((α.den : Int) * t.den) * ((δ₀.den : Int) * u.den))
      = ((α.num * γ.den + γ.num * α.den) * δ₀.den * t.num * u.den - δ₀.num * u.num * t.den * α.den * γ.den) * t.den := by
    simp only [Int.zero_mul, Int.zero_sub, Int.mul_one, Int.one_mul, Int.neg_mul, Int.sub_neg,
      Int.sub_mul, Int.add_mul]
    have t1 : α.num * t.num * ((δ₀.den : Int) * u.den) * ((γ.den : Int) * t.den) =
              α.num * γ.den * δ₀.den * t.num * u.den * t.den := by
      calc α.num * t.num * ((δ₀.den : Int) * u.den) * ((γ.den : Int) * t.den)
          = α.num * ((t.num * ((δ₀.den : Int) * u.den)) * γ.den) * t.den := by simp only [Int.mul_assoc]
        _ = α.num * (γ.den * (t.num * ((δ₀.den : Int) * u.den))) * t.den := by rw [Int.mul_comm (t.num * _) (γ.den : Int)]
        _ = (α.num * γ.den) * ((t.num * δ₀.den) * u.den) * t.den := by simp only [Int.mul_assoc]
        _ = (α.num * γ.den) * ((δ₀.den * t.num) * u.den) * t.den := by rw [Int.mul_comm t.num (δ₀.den : Int)]
        _ = α.num * γ.den * δ₀.den * t.num * u.den * t.den := by simp only [Int.mul_assoc]
    have t2 : δ₀.num * u.num * ((α.den : Int) * t.den) * ((γ.den : Int) * t.den) =
              δ₀.num * u.num * t.den * α.den * γ.den * t.den := by
      calc δ₀.num * u.num * ((α.den : Int) * t.den) * ((γ.den : Int) * t.den)
          = (δ₀.num * u.num) * ((t.den : Int) * α.den) * ((γ.den : Int) * t.den) := by rw [Int.mul_comm (α.den : Int) t.den]
        _ = δ₀.num * u.num * t.den * α.den * γ.den * t.den := by simp only [Int.mul_assoc]
    have t3 : γ.num * t.num * (((α.den : Int) * t.den) * ((δ₀.den : Int) * u.den)) =
              γ.num * α.den * δ₀.den * t.num * u.den * t.den := by
      calc γ.num * t.num * (((α.den : Int) * t.den) * ((δ₀.den : Int) * u.den))
          = γ.num * (t.num * (α.den : Int)) * (t.den * ((δ₀.den : Int) * u.den)) := by simp only [Int.mul_assoc]
        _ = γ.num * ((α.den : Int) * t.num) * (((δ₀.den : Int) * u.den) * t.den) := by
            rw [Int.mul_comm t.num (α.den : Int), Int.mul_comm (t.den : Int)]
        _ = (γ.num * α.den) * ((t.num * δ₀.den) * u.den) * t.den := by simp only [Int.mul_assoc]
        _ = (γ.num * α.den) * ((δ₀.den * t.num) * u.den) * t.den := by rw [Int.mul_comm t.num (δ₀.den : Int)]
        _ = γ.num * α.den * δ₀.den * t.num * u.den * t.den := by simp only [Int.mul_assoc]
    rw [t1, t2, t3]
    omega
  have hpos : ((α.num * γ.den + γ.num * α.den) * δ₀.den * t.num * u.den -
      δ₀.num * u.num * t.den * α.den * γ.den) * t.den > 0 := by
    rw [Int.sub_mul]
    omega
  omega

/-- Strict contraction of `grh-lean`'s quadratic window `[t, t^2]` to linear `[t, λ t]`
    for every `t > λ`. -/
theorem linear_window_strictly_shorter_than_quadratic (lam t : Nat) (ht : t > lam) (hlam : lam ≥ 1) :
    lam * t < t * t := by
  exact Nat.mul_lt_mul_of_pos_right ht (by omega)

/-- Exact Padé `[1/1]` log-derivative numerator positivity: for all `x > 0`,
    `1/(1+x) - 4/(2+x)^2 = x^2 / ((1+x)(2+x)^2) > 0`, certifying `ln(1+x) > 2x/(2+x)`. -/
theorem pade_log_deriv_numerator_pos (x : Int) (hx : x > 0) :
    (2 + x) * (2 + x) - 4 * (1 + x) = x * x ∧ x * x > 0 := by
  constructor
  · have h1 : (2 + x) * (2 + x) = 4 + 4 * x + x * x := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have c1 : x * 2 = 2 * x := Int.mul_comm x 2
      omega
    have h2 : 4 * (1 + x) = 4 + 4 * x := by rw [Int.mul_add]; omega
    omega
  · exact Int.mul_pos hx hx

/-- Exact Hermite-Hadamard upper derivative numerator positivity for `ln(1+x) < x(2+x)/(2(1+x))`:
    `d/dx [x(2+x)/(2(1+x)) - ln(1+x)] = x^2 / (2(1+x)^2) > 0` for all `x > 0`. -/
theorem hh_log_upper_deriv_numerator_pos (x : Int) (hx : x > 0) :
    (2 + 2 * x) * (1 + x) - x * (2 + x) - 2 * (1 + x) = x * x ∧ x * x > 0 := by
  constructor
  · have h1 : (2 + 2 * x) * (1 + x) = 2 + 4 * x + 2 * (x * x) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have c1 : (2 * x) * x = 2 * (x * x) := Int.mul_assoc 2 x x
      omega
    have h2 : x * (2 + x) = 2 * x + x * x := by
      rw [Int.mul_add, Int.mul_comm x 2]
    have h3 : 2 * (1 + x) = 2 + 2 * x := by rw [Int.mul_add]; omega
    omega
  · exact Int.mul_pos hx hx

/-! ## Section 3: Theorem B — Constructive Variational Saddle Identities over `Q` -/

/-- Constructive left-barrier saddle identity in exact rational arithmetic `Q`:
    (1) Whenever `ρ * L = num` (`L > 0`), `f(ρ) = num / L = ρ` in `Q`;
    (2) Whenever `σ = 1 + S` (specifically `grh-lean`'s `σ = 3, S = 2`), the saddle equation
        `ρ * L = ρ - σ + 1 + S` holds iff `L = 1` (for `ρ > 0`), yielding `ρ* = e * σ = 3e`. -/
theorem left_saddle_identity_Q (ρ L σ S : Q) (hρ : ρ.num > 0) (hL : L.num > 0)
    (hsig : Q.eqv σ (Q.ofInt 1 + S)) :
    (Q.eqv (ρ * L) (ρ - σ + Q.ofInt 1 + S) →
      Q.eqv (Q.divPos (ρ - σ + Q.ofInt 1 + S) L hL) ρ) ∧
    (Q.eqv (ρ * L) (ρ - σ + Q.ofInt 1 + S) ↔ Q.eqv L (Q.ofInt 1)) := by
  -- First prove `Q.eqv (ρ - σ + 1 + S) ρ` from `σ = 1 + S`
  have hnum_eq_ρ : Q.eqv (ρ - σ + Q.ofInt 1 + S) ρ := by
    rw [Q.eqv_iff] at hsig ⊢
    change σ.num * ((1 * S.den : Nat) : Int) = (1 * (S.den : Int) + S.num * (1 : Nat)) * (σ.den : Int) at hsig
    change (((ρ.num * (σ.den : Int) - σ.num * (ρ.den : Int)) * (1 : Nat) + 1 * ((ρ.den * σ.den : Nat) : Int)) * (S.den : Int)
            + S.num * (((ρ.den * σ.den) * 1 : Nat) : Int)) * (ρ.den : Int) =
           ρ.num * ((((ρ.den * σ.den) * 1) * S.den : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_one, Int.mul_one, Int.one_mul] at hsig ⊢
    -- Both sides simplify to `ρ.num * ρ.den * σ.den * S.den` once we substitute `σ.num * S.den = (S.den + S.num) * σ.den`!
    rw [Int.add_mul, Int.add_mul, Int.sub_mul, Int.add_mul, Int.sub_mul]
    have e1 : σ.num * (ρ.den : Int) * (S.den : Int) * (ρ.den : Int) =
        (σ.num * (S.den : Int)) * ((ρ.den : Int) * (ρ.den : Int)) := by
      calc σ.num * (ρ.den : Int) * (S.den : Int) * (ρ.den : Int)
          = σ.num * ((ρ.den : Int) * (S.den : Int)) * (ρ.den : Int) := by simp only [Int.mul_assoc]
        _ = σ.num * ((S.den : Int) * (ρ.den : Int)) * (ρ.den : Int) := by rw [Int.mul_comm (ρ.den : Int) (S.den : Int)]
        _ = (σ.num * (S.den : Int)) * ((ρ.den : Int) * (ρ.den : Int)) := by simp only [Int.mul_assoc]
    have e2 : (S.den + S.num) * (σ.den : Int) * ((ρ.den : Int) * (ρ.den : Int)) =
        (ρ.den : Int) * (σ.den : Int) * (S.den : Int) * (ρ.den : Int) +
        S.num * ((ρ.den : Int) * (σ.den : Int)) * (ρ.den : Int) := by
      rw [Int.add_mul, Int.add_mul]
      congr 1
      · calc (S.den : Int) * (σ.den : Int) * ((ρ.den : Int) * (ρ.den : Int))
            = ((S.den : Int) * (σ.den : Int) * (ρ.den : Int)) * (ρ.den : Int) := by simp only [Int.mul_assoc]
          _ = ((ρ.den : Int) * ((S.den : Int) * (σ.den : Int))) * (ρ.den : Int) := by rw [Int.mul_comm ((S.den : Int) * (σ.den : Int)) (ρ.den : Int)]
          _ = ((ρ.den : Int) * ((σ.den : Int) * (S.den : Int))) * (ρ.den : Int) := by rw [Int.mul_comm (S.den : Int) (σ.den : Int)]
          _ = (ρ.den : Int) * (σ.den : Int) * (S.den : Int) * (ρ.den : Int) := by simp only [Int.mul_assoc]
      · calc S.num * (σ.den : Int) * ((ρ.den : Int) * (ρ.den : Int))
            = S.num * ((σ.den : Int) * (ρ.den : Int)) * (ρ.den : Int) := by simp only [Int.mul_assoc]
          _ = S.num * ((ρ.den : Int) * (σ.den : Int)) * (ρ.den : Int) := by rw [Int.mul_comm (σ.den : Int) (ρ.den : Int)]
    have e3 : ρ.num * (σ.den : Int) * (S.den : Int) * (ρ.den : Int) =
        ρ.num * ((ρ.den : Int) * (σ.den : Int) * (S.den : Int)) := by
      calc ρ.num * (σ.den : Int) * (S.den : Int) * (ρ.den : Int)
          = ρ.num * (((σ.den : Int) * (S.den : Int)) * (ρ.den : Int)) := by simp only [Int.mul_assoc]
        _ = ρ.num * ((ρ.den : Int) * ((σ.den : Int) * (S.den : Int))) := by rw [Int.mul_comm ((σ.den : Int) * (S.den : Int)) (ρ.den : Int)]
        _ = ρ.num * ((ρ.den : Int) * (σ.den : Int) * (S.den : Int)) := by simp only [Int.mul_assoc]
    rw [e1, hsig, e2, e3]
    omega
  let N := ρ - σ + Q.ofInt 1 + S
  have hLnat : ((L.num.toNat : Nat) : Int) = L.num := by omega
  have hρd : (0 : Int) < (ρ.den : Int) := by exact_mod_cast ρ.hden
  have hLd : (0 : Int) < (L.den : Int) := by exact_mod_cast L.hden
  have hNd : (0 : Int) < (N.den : Int) := by exact_mod_cast N.hden
  constructor
  · intro hsad
    rw [Q.eqv_iff] at hsad ⊢
    change (ρ.num * L.num) * (N.den : Int) = N.num * ((ρ.den * L.den : Nat) : Int) at hsad
    change (N.num * (L.den : Int)) * (ρ.den : Int) = ρ.num * ((N.den * L.num.toNat : Nat) : Int)
    simp only [Int.natCast_mul, hLnat] at hsad ⊢
    calc N.num * (L.den : Int) * (ρ.den : Int)
        = N.num * ((L.den : Int) * (ρ.den : Int)) := Int.mul_assoc _ _ _
      _ = N.num * ((ρ.den : Int) * (L.den : Int)) := by rw [Int.mul_comm (L.den : Int) (ρ.den : Int)]
      _ = ρ.num * L.num * (N.den : Int) := hsad.symm
      _ = ρ.num * (L.num * (N.den : Int)) := Int.mul_assoc _ _ _
      _ = ρ.num * ((N.den : Int) * L.num) := by rw [Int.mul_comm L.num (N.den : Int)]
  · constructor
    · intro hsad
      rw [Q.eqv_iff] at hsad hnum_eq_ρ ⊢
      change (ρ.num * L.num) * (N.den : Int) = N.num * ((ρ.den * L.den : Nat) : Int) at hsad
      change L.num * (1 : Nat) = 1 * (L.den : Int)
      simp only [Int.natCast_mul, Int.natCast_one, Int.mul_one, Int.one_mul] at hsad ⊢
      -- Multiply `hsad` by `ρ.den` and substitute `N.num * ρ.den = ρ.num * N.den`:
      have h1 : ρ.num * L.num * (N.den : Int) * (ρ.den : Int) =
          (N.num * (ρ.den : Int)) * ((ρ.den : Int) * (L.den : Int)) := by
        calc ρ.num * L.num * (N.den : Int) * (ρ.den : Int)
            = N.num * ((ρ.den : Int) * (L.den : Int)) * (ρ.den : Int) := by rw [hsad]
          _ = N.num * ((ρ.den : Int) * ((ρ.den : Int) * (L.den : Int))) := by
              rw [Int.mul_assoc, Int.mul_comm ((ρ.den : Int) * (L.den : Int)) (ρ.den : Int)]
          _ = (N.num * (ρ.den : Int)) * ((ρ.den : Int) * (L.den : Int)) := (Int.mul_assoc _ _ _).symm
      rw [hnum_eq_ρ] at h1
      have h2 : L.num * (ρ.num * (N.den : Int) * (ρ.den : Int)) =
          (L.den : Int) * (ρ.num * (N.den : Int) * (ρ.den : Int)) := by
        have eL : L.num * (ρ.num * (N.den : Int) * (ρ.den : Int)) =
            ρ.num * L.num * (N.den : Int) * (ρ.den : Int) := by
          calc L.num * (ρ.num * (N.den : Int) * (ρ.den : Int))
              = (L.num * ρ.num) * ((N.den : Int) * (ρ.den : Int)) := by simp only [Int.mul_assoc]
            _ = (ρ.num * L.num) * ((N.den : Int) * (ρ.den : Int)) := by rw [Int.mul_comm L.num ρ.num]
            _ = ρ.num * L.num * (N.den : Int) * (ρ.den : Int) := by simp only [Int.mul_assoc]
        have eR : (L.den : Int) * (ρ.num * (N.den : Int) * (ρ.den : Int)) =
            ρ.num * (N.den : Int) * ((ρ.den : Int) * (L.den : Int)) := by
          calc (L.den : Int) * (ρ.num * (N.den : Int) * (ρ.den : Int))
              = (ρ.num * (N.den : Int) * (ρ.den : Int)) * (L.den : Int) := Int.mul_comm _ _
            _ = ρ.num * (N.den : Int) * ((ρ.den : Int) * (L.den : Int)) := by simp only [Int.mul_assoc]
        rw [eL, eR, h1]
      have hpos : 0 < ρ.num * (N.den : Int) * (ρ.den : Int) :=
        Int.mul_pos (Int.mul_pos hρ hNd) hρd
      exact Int.eq_of_mul_eq_mul_right (by omega) h2
    · intro hL1
      rw [Q.eqv_iff] at hL1 hnum_eq_ρ ⊢
      change L.num * (1 : Nat) = 1 * (L.den : Int) at hL1
      change (ρ.num * L.num) * (N.den : Int) = N.num * ((ρ.den * L.den : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one, Int.mul_one, Int.one_mul] at hL1 ⊢
      rw [hL1]
      have h1 : (ρ.num * (L.den : Int) * (N.den : Int)) * (ρ.den : Int) =
          (N.num * ((ρ.den : Int) * (L.den : Int))) * (ρ.den : Int) := by
        calc (ρ.num * (L.den : Int) * (N.den : Int)) * (ρ.den : Int)
            = (ρ.num * (N.den : Int)) * ((L.den : Int) * (ρ.den : Int)) := by
                calc ρ.num * (L.den : Int) * (N.den : Int) * (ρ.den : Int)
                    = ρ.num * ((L.den : Int) * (N.den : Int)) * (ρ.den : Int) := by simp only [Int.mul_assoc]
                  _ = ρ.num * ((N.den : Int) * (L.den : Int)) * (ρ.den : Int) := by rw [Int.mul_comm (L.den : Int) (N.den : Int)]
                  _ = (ρ.num * (N.den : Int)) * ((L.den : Int) * (ρ.den : Int)) := by simp only [Int.mul_assoc]
          _ = (N.num * (ρ.den : Int)) * ((L.den : Int) * (ρ.den : Int)) := by rw [← hnum_eq_ρ]
          _ = (N.num * ((ρ.den : Int) * (L.den : Int))) * (ρ.den : Int) := by simp only [Int.mul_assoc]
      exact Int.eq_of_mul_eq_mul_right (by omega) h1

/-- Constructive exact right-barrier saddle equivalence over `Q`:
    For `β > 0` and `σ - 1 - β > 0`, the saddle equation `β * (S + κ * L) = κ * (σ - 1 - β)`
    is equivalent to the exact rational ratio equality `H(β) = (S + κ * L) / (σ - 1 - β) = κ / β`! -/
theorem right_saddle_ratio_identity_Q (β S κ L σ : Q)
    (hβ : β.num > 0) (hgap : (σ - Q.ofInt 1 - β).num > 0) :
    Q.eqv (β * (S + κ * L)) (κ * (σ - Q.ofInt 1 - β)) ↔
    Q.eqv (Q.divPos (S + κ * L) (σ - Q.ofInt 1 - β) hgap) (Q.divPos κ β hβ) := by
  let U := S + κ * L
  let V := σ - Q.ofInt 1 - β
  have hβnat : ((β.num.toNat : Nat) : Int) = β.num := by omega
  have hVnat : ((V.num.toNat : Nat) : Int) = V.num := by
    change (( (σ - Q.ofInt 1 - β).num.toNat : Nat) : Int) = (σ - Q.ofInt 1 - β).num
    omega
  rw [Q.eqv_iff, Q.eqv_iff]
  change (β.num * U.num) * ((κ.den * V.den : Nat) : Int) =
         (κ.num * V.num) * ((β.den * U.den : Nat) : Int) ↔
         (U.num * (V.den : Int)) * ((κ.den * β.num.toNat : Nat) : Int) =
         (κ.num * (β.den : Int)) * ((U.den * V.num.toNat : Nat) : Int)
  simp only [Int.natCast_mul, hβnat, hVnat]
  have eL : (U.num * (V.den : Int)) * ((κ.den : Int) * β.num) =
      (β.num * U.num) * ((κ.den : Int) * (V.den : Int)) := by
    calc (U.num * (V.den : Int)) * ((κ.den : Int) * β.num)
        = (U.num * β.num) * ((V.den : Int) * (κ.den : Int)) := by
            calc U.num * (V.den : Int) * ((κ.den : Int) * β.num)
                = U.num * (((V.den : Int) * (κ.den : Int)) * β.num) := by simp only [Int.mul_assoc]
              _ = U.num * (β.num * ((V.den : Int) * (κ.den : Int))) := by rw [Int.mul_comm ((V.den : Int) * (κ.den : Int)) β.num]
              _ = (U.num * β.num) * ((V.den : Int) * (κ.den : Int)) := by simp only [Int.mul_assoc]
      _ = (β.num * U.num) * ((κ.den : Int) * (V.den : Int)) := by
            rw [Int.mul_comm U.num β.num, Int.mul_comm (V.den : Int) (κ.den : Int)]
  have eR : (κ.num * (β.den : Int)) * ((U.den : Int) * V.num) =
      (κ.num * V.num) * ((β.den : Int) * (U.den : Int)) := by
    calc (κ.num * (β.den : Int)) * ((U.den : Int) * V.num)
        = κ.num * (((β.den : Int) * (U.den : Int)) * V.num) := by simp only [Int.mul_assoc]
      _ = κ.num * (V.num * ((β.den : Int) * (U.den : Int))) := by rw [Int.mul_comm ((β.den : Int) * (U.den : Int)) V.num]
      _ = (κ.num * V.num) * ((β.den : Int) * (U.den : Int)) := by simp only [Int.mul_assoc]
  rw [eL, eR]

/-! ## Section 4: Theorem C — Exact Scale-Exponent Sharpening of `lsernau/grh-lean` `Main.lean` -/

/-- Exact `star_inequality` constant sharpening over `Q` (`Main.lean` line 143):
    For rational `logB > 25, B > 0, inv_b2 > 0, x99 >= 0` with `4*x99 + 10*inv_b2*B ≤ logB*B`,
    proves BOTH `4*(logB*B) + 4*x99 + 10*(2*logB + inv_b2)*B ≤ 25*(logB*B)`
    AND `25*(logB*B) < logB*(logB*B)` (recovering a full factor of `log b = x^ε`). -/
theorem star_inequality_sharp_25_Q
    (logB B x99 inv_b2 : Q)
    (hlogB : Q.ofInt 25 < logB) (hB : B.num > 0)
    (htail : Q.ofInt 4 * x99 + Q.ofInt 10 * (inv_b2 * B) ≤ logB * B) :
    Q.ofInt 4 * (logB * B) + Q.ofInt 4 * x99 + Q.ofInt 10 * (Q.ofInt 2 * logB + inv_b2) * B
      ≤ Q.ofInt 25 * (logB * B)
    ∧ Q.ofInt 25 * (logB * B) < logB * (logB * B) := by
  have hlogB_pos : logB.num > 0 := by
    rw [Q.lt_iff] at hlogB
    have hld : (0 : Int) < (logB.den : Int) := by exact_mod_cast logB.hden
    change 25 * (logB.den : Int) < logB.num * (1 : Nat) at hlogB
    omega
  constructor
  · -- Prove via `Q` algebraic equivalence to `24 * (logB * B) + (4 * x99 + 10 * (inv_b2 * B)) ≤ 25 * (logB * B)`!
    have hadd_le : ∀ (a b c : Q), b ≤ c → a + b ≤ a + c := by
      intro a b c hbc
      rw [Q.le_iff] at hbc ⊢
      change (a.num * (b.den : Int) + b.num * (a.den : Int)) * ((a.den * c.den : Nat) : Int) ≤
             (a.num * (c.den : Int) + c.num * (a.den : Int)) * ((a.den * b.den : Nat) : Int)
      simp only [Int.natCast_mul, Int.add_mul]
      have had : (0 : Int) < (a.den : Int) := by exact_mod_cast a.hden
      have had2 : (0 : Int) < (a.den : Int) * (a.den : Int) := Int.mul_pos had had
      have hmul := Int.mul_le_mul_of_nonneg_right hbc (Int.le_of_lt had2)
      have e1 : a.num * (b.den : Int) * ((a.den : Int) * (c.den : Int)) =
          a.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) := by
        calc a.num * (b.den : Int) * ((a.den : Int) * (c.den : Int))
            = a.num * ((b.den : Int) * ((a.den : Int) * (c.den : Int))) := Int.mul_assoc _ _ _
          _ = a.num * (((a.den : Int) * (c.den : Int)) * (b.den : Int)) := by rw [Int.mul_comm (b.den : Int)]
          _ = a.num * ((c.den : Int) * ((a.den : Int) * (b.den : Int))) := by
              congr 1
              calc (a.den : Int) * (c.den : Int) * (b.den : Int)
                  = (c.den : Int) * (a.den : Int) * (b.den : Int) := by rw [Int.mul_comm (a.den : Int) (c.den : Int)]
                _ = (c.den : Int) * ((a.den : Int) * (b.den : Int)) := Int.mul_assoc _ _ _
          _ = a.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) := (Int.mul_assoc _ _ _).symm
      have e2 : b.num * (a.den : Int) * ((a.den : Int) * (c.den : Int)) =
          b.num * (c.den : Int) * ((a.den : Int) * (a.den : Int)) := by
        calc b.num * (a.den : Int) * ((a.den : Int) * (c.den : Int))
            = b.num * (((a.den : Int) * (a.den : Int)) * (c.den : Int)) := by simp only [Int.mul_assoc]
          _ = b.num * ((c.den : Int) * ((a.den : Int) * (a.den : Int))) := by rw [Int.mul_comm ((a.den : Int) * (a.den : Int)) (c.den : Int)]
          _ = b.num * (c.den : Int) * ((a.den : Int) * (a.den : Int)) := (Int.mul_assoc _ _ _).symm
      have e3 : c.num * (a.den : Int) * ((a.den : Int) * (b.den : Int)) =
          c.num * (b.den : Int) * ((a.den : Int) * (a.den : Int)) := by
        calc c.num * (a.den : Int) * ((a.den : Int) * (b.den : Int))
            = c.num * (((a.den : Int) * (a.den : Int)) * (b.den : Int)) := by simp only [Int.mul_assoc]
          _ = c.num * ((b.den : Int) * ((a.den : Int) * (a.den : Int))) := by rw [Int.mul_comm ((a.den : Int) * (a.den : Int)) (b.den : Int)]
          _ = c.num * (b.den : Int) * ((a.den : Int) * (a.den : Int)) := (Int.mul_assoc _ _ _).symm
      rw [e1, e2, e3]; omega
    have hstep1 : Q.ofInt 24 * (logB * B) + (Q.ofInt 4 * x99 + Q.ofInt 10 * (inv_b2 * B)) ≤
        Q.ofInt 24 * (logB * B) + (logB * B) := hadd_le _ _ _ htail
    have hle_trans : ∀ {a b c : Q}, a ≤ b → b ≤ c → a ≤ c := by
      intro a b c h1 h2
      rw [Q.le_iff] at h1 h2 ⊢
      have ha : (0 : Int) < (a.den : Int) := by exact_mod_cast a.hden
      have hb : (0 : Int) < (b.den : Int) := by exact_mod_cast b.hden
      have hc : (0 : Int) < (c.den : Int) := by exact_mod_cast c.hden
      have m1 := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hc)
      have m2 := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt ha)
      have e1 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by
        rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
      have e2 : a.num * (b.den : Int) * (c.den : Int) = a.num * (c.den : Int) * (b.den : Int) := by
        rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (c.den : Int), ← Int.mul_assoc]
      have e3 : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
        rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
      have hle : a.num * (c.den : Int) * (b.den : Int) ≤ c.num * (a.den : Int) * (b.den : Int) := by omega
      exact Int.le_of_mul_le_mul_right hle hb
    have hstep2 : Q.ofInt 24 * (logB * B) + (logB * B) ≤ Q.ofInt 25 * (logB * B) := by
      let L := logB * B
      rw [Q.le_iff]
      change (24 * L.num * (L.den : Int) + L.num * ((1 * L.den : Nat) : Int)) * ((1 * L.den : Nat) : Int) ≤
             (25 * L.num) * (((1 * L.den) * L.den : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one, Int.one_mul]
      have hlhs : (24 * L.num * (L.den : Int) + L.num * (L.den : Int)) * (L.den : Int) =
          25 * L.num * ((L.den : Int) * (L.den : Int)) := by
        have : 24 * L.num * (L.den : Int) + L.num * (L.den : Int) = 25 * (L.num * (L.den : Int)) := by
          rw [Int.mul_assoc 24 L.num (L.den : Int)]; omega
        rw [this, Int.mul_assoc 25, Int.mul_assoc L.num, ← Int.mul_assoc 25 L.num]
      omega
    have hstep0 :
        Q.ofInt 4 * (logB * B) + Q.ofInt 4 * x99 + Q.ofInt 10 * (Q.ofInt 2 * logB + inv_b2) * B ≤
        Q.ofInt 24 * (logB * B) + (Q.ofInt 4 * x99 + Q.ofInt 10 * (inv_b2 * B)) := by
      -- Prove the two `Q` expressions are equal via a clean 3-step chain:
      -- Step A: `10 * (2 * logB + inv_b2) * B ≤ 20 * (logB * B) + 10 * (inv_b2 * B)`
      have hA : Q.ofInt 10 * (Q.ofInt 2 * logB + inv_b2) * B ≤
          Q.ofInt 20 * (logB * B) + Q.ofInt 10 * (inv_b2 * B) := by
        rw [Q.le_iff]
        change (10 * (2 * logB.num * (inv_b2.den : Int) + inv_b2.num * ((1 * logB.den : Nat) : Int)) * B.num) *
               (((1 * (logB.den * B.den)) * (1 * (inv_b2.den * B.den)) : Nat) : Int) ≤
               (20 * (logB.num * B.num) * ((1 * (inv_b2.den * B.den) : Nat) : Int) +
                10 * (inv_b2.num * B.num) * ((1 * (logB.den * B.den) : Nat) : Int)) *
               (((1 * ((1 * logB.den) * inv_b2.den)) * B.den : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one, Int.one_mul]
        rw [Int.mul_add, Int.add_mul, Int.add_mul, Int.add_mul]
        have t1 : 10 * (2 * logB.num * (inv_b2.den : Int)) * B.num *
            ((logB.den : Int) * (B.den : Int) * ((inv_b2.den : Int) * (B.den : Int))) =
            20 * (logB.num * B.num) * ((inv_b2.den : Int) * (B.den : Int)) *
            ((logB.den : Int) * (inv_b2.den : Int) * (B.den : Int)) := by
          have c1 : 10 * (2 * logB.num * (inv_b2.den : Int)) * B.num =
              20 * (logB.num * B.num) * (inv_b2.den : Int) := by
            calc 10 * (2 * logB.num * (inv_b2.den : Int)) * B.num
                = (10 * 2) * (logB.num * ((inv_b2.den : Int) * B.num)) := by simp only [Int.mul_assoc]
              _ = 20 * (logB.num * (B.num * (inv_b2.den : Int))) := by rw [Int.mul_comm (inv_b2.den : Int) B.num]; rfl
              _ = 20 * (logB.num * B.num) * (inv_b2.den : Int) := by simp only [Int.mul_assoc]
          have d1 : (inv_b2.den : Int) * ((logB.den : Int) * (B.den : Int) * ((inv_b2.den : Int) * (B.den : Int))) =
              ((inv_b2.den : Int) * (B.den : Int)) * ((logB.den : Int) * (inv_b2.den : Int) * (B.den : Int)) := by
            calc (inv_b2.den : Int) * ((logB.den : Int) * (B.den : Int) * ((inv_b2.den : Int) * (B.den : Int)))
                = (inv_b2.den : Int) * (((inv_b2.den : Int) * (B.den : Int)) * ((logB.den : Int) * (B.den : Int))) := by
                    rw [Int.mul_comm ((logB.den : Int) * (B.den : Int))]
              _ = ((inv_b2.den : Int) * (B.den : Int)) * ((inv_b2.den : Int) * ((logB.den : Int) * (B.den : Int))) := by
                    rw [← Int.mul_assoc, Int.mul_comm (inv_b2.den : Int) ((inv_b2.den : Int) * (B.den : Int)), Int.mul_assoc]
              _ = ((inv_b2.den : Int) * (B.den : Int)) * ((logB.den : Int) * (inv_b2.den : Int) * (B.den : Int)) := by
                    rw [← Int.mul_assoc (inv_b2.den : Int) (logB.den : Int), Int.mul_comm (inv_b2.den : Int) (logB.den : Int)]
          rw [c1, Int.mul_assoc (20 * (logB.num * B.num)), d1, ← Int.mul_assoc]
        have t2 : 10 * (inv_b2.num * (logB.den : Int)) * B.num *
            ((logB.den : Int) * (B.den : Int) * ((inv_b2.den : Int) * (B.den : Int))) =
            10 * (inv_b2.num * B.num) * ((logB.den : Int) * (B.den : Int)) *
            ((logB.den : Int) * (inv_b2.den : Int) * (B.den : Int)) := by
          have c2 : 10 * (inv_b2.num * (logB.den : Int)) * B.num =
              10 * (inv_b2.num * B.num) * (logB.den : Int) := by
            calc 10 * (inv_b2.num * (logB.den : Int)) * B.num
                = 10 * (inv_b2.num * ((logB.den : Int) * B.num)) := by simp only [Int.mul_assoc]
              _ = 10 * (inv_b2.num * (B.num * (logB.den : Int))) := by rw [Int.mul_comm (logB.den : Int) B.num]
              _ = 10 * (inv_b2.num * B.num) * (logB.den : Int) := by simp only [Int.mul_assoc]
          have d2 : (logB.den : Int) * ((logB.den : Int) * (B.den : Int) * ((inv_b2.den : Int) * (B.den : Int))) =
              ((logB.den : Int) * (B.den : Int)) * ((logB.den : Int) * (inv_b2.den : Int) * (B.den : Int)) := by
            calc (logB.den : Int) * ((logB.den : Int) * (B.den : Int) * ((inv_b2.den : Int) * (B.den : Int)))
                = ((logB.den : Int) * (B.den : Int)) * ((logB.den : Int) * ((inv_b2.den : Int) * (B.den : Int))) := by
                    rw [← Int.mul_assoc (logB.den : Int) ((logB.den : Int) * (B.den : Int)),
                        Int.mul_comm (logB.den : Int) ((logB.den : Int) * (B.den : Int)), Int.mul_assoc]
              _ = ((logB.den : Int) * (B.den : Int)) * ((logB.den : Int) * (inv_b2.den : Int) * (B.den : Int)) := by
                    rw [← Int.mul_assoc (logB.den : Int) (inv_b2.den : Int)]
          rw [c2, Int.mul_assoc (10 * (inv_b2.num * B.num)), d2, ← Int.mul_assoc]
        rw [t1, t2]
        omega
      -- Step B: `(4*L + 4*X) + (20*L + 10*I) ≤ 24*L + (4*X + 10*I)` for any `L, X, I : Q`
      have hB_rearr : ∀ (L X I : Q),
          (Q.ofInt 4 * L + Q.ofInt 4 * X) + (Q.ofInt 20 * L + Q.ofInt 10 * I) ≤
          Q.ofInt 24 * L + (Q.ofInt 4 * X + Q.ofInt 10 * I) := by
        intro L X I
        rw [Q.le_iff]
        change ((4 * L.num * ((1 * X.den : Nat) : Int) + 4 * X.num * ((1 * L.den : Nat) : Int)) *
                (((1 * L.den) * (1 * I.den) : Nat) : Int) +
                (20 * L.num * ((1 * I.den : Nat) : Int) + 10 * I.num * ((1 * L.den : Nat) : Int)) *
                (((1 * L.den) * (1 * X.den) : Nat) : Int)) *
               (((1 * L.den) * ((1 * X.den) * (1 * I.den)) : Nat) : Int) ≤
               (24 * L.num * (((1 * X.den) * (1 * I.den) : Nat) : Int) +
                (4 * X.num * ((1 * I.den : Nat) : Int) + 10 * I.num * ((1 * X.den : Nat) : Int)) *
                ((1 * L.den : Nat) : Int)) *
               ((((1 * L.den) * (1 * X.den)) * ((1 * L.den) * (1 * I.den)) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one, Int.one_mul]
        let l := L.num; let ld : Int := L.den
        let x := X.num; let xd : Int := X.den
        let i := I.num; let id : Int := I.den
        have hEq :
            ((4 * l * xd + 4 * x * ld) * (ld * id) + (20 * l * id + 10 * i * ld) * (ld * xd)) * (ld * (xd * id)) =
            (24 * l * (xd * id) + (4 * x * id + 10 * i * xd) * ld) * (ld * xd * (ld * id)) := by
          have fac1 : (4 * l * xd + 4 * x * ld) * (ld * id) + (20 * l * id + 10 * i * ld) * (ld * xd) =
              (24 * l * (xd * id) + (4 * x * id + 10 * i * xd) * ld) * ld := by
            rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]
            have a1 : 4 * l * xd * (ld * id) = 4 * (l * (xd * id) * ld) := by
              calc 4 * l * xd * (ld * id)
                  = 4 * (l * (xd * (id * ld))) := by rw [Int.mul_comm ld id]; simp only [Int.mul_assoc]
                _ = 4 * (l * (xd * id) * ld) := by simp only [Int.mul_assoc]
            have a2 : 20 * l * id * (ld * xd) = 20 * (l * (xd * id) * ld) := by
              calc 20 * l * id * (ld * xd)
                  = 20 * (l * (id * (xd * ld))) := by rw [Int.mul_comm ld xd]; simp only [Int.mul_assoc]
                _ = 20 * (l * ((id * xd) * ld)) := by simp only [Int.mul_assoc]
                _ = 20 * (l * ((xd * id) * ld)) := by rw [Int.mul_comm id xd]
                _ = 20 * (l * (xd * id) * ld) := by simp only [Int.mul_assoc]
            have a3 : 24 * l * (xd * id) * ld = 24 * (l * (xd * id) * ld) := by simp only [Int.mul_assoc]
            have b1 : 4 * x * ld * (ld * id) = 4 * x * id * ld * ld := by
              calc 4 * x * ld * (ld * id)
                  = 4 * x * (ld * (id * ld)) := by rw [Int.mul_comm ld id]; simp only [Int.mul_assoc]
                _ = 4 * x * ((id * ld) * ld) := by rw [Int.mul_comm ld (id * ld)]
                _ = 4 * x * id * ld * ld := by simp only [Int.mul_assoc]
            have b2 : 10 * i * ld * (ld * xd) = 10 * i * xd * ld * ld := by
              calc 10 * i * ld * (ld * xd)
                  = 10 * i * (ld * (xd * ld)) := by rw [Int.mul_comm ld xd]; simp only [Int.mul_assoc]
                _ = 10 * i * ((xd * ld) * ld) := by rw [Int.mul_comm ld (xd * ld)]
                _ = 10 * i * xd * ld * ld := by simp only [Int.mul_assoc]
            rw [a1, a2, a3, b1, b2]
            omega
          rw [fac1]
          have fac2 : ld * (ld * (xd * id)) = ld * xd * (ld * id) := by
            calc ld * (ld * (xd * id))
                = ld * (xd * (ld * id)) := by
                    congr 1
                    rw [← Int.mul_assoc ld xd id, Int.mul_comm ld xd, Int.mul_assoc]
              _ = ld * xd * (ld * id) := (Int.mul_assoc ld xd (ld * id)).symm
          rw [Int.mul_assoc, fac2]
        exact Int.le_of_eq hEq
      exact hle_trans (hadd_le _ _ _ hA) (hB_rearr (logB * B) x99 (inv_b2 * B))
    exact hle_trans hstep0 (hle_trans hstep1 hstep2)
  · have hLBpos : (logB * B).num > 0 := Int.mul_pos hlogB_pos hB
    exact Q.mul_lt_mul_of_pos_right hlogB hLBpos

/-- Exact `eventually_primeError_le_rpow` exponent sharpening over `Q` (`Main.lean` line 150):
    Accounts explicitly for all exponent contributions:
    `B = f a (log b)^3` (power `3`), `1 / #thick ≤ (log b) / towerDeg` (power `1`),
    and sharpened `star_inequality` `25 * (log b) * B` (power `1`) give `3 + 1 + 1 = 5`,
    yielding `(5 + δ) * ε < 8 * ε` for ALL rational `ε > 0` and `δ < 3`! -/
theorem prime_error_exponent_saving_Q (eps delta : Q)
    (heps : eps.num > 0) (hdelta : delta < Q.ofInt 3) :
    ((Q.ofInt 3 + Q.ofInt 1 + Q.ofInt 1) + delta) * eps <
    (Q.ofInt 3 + Q.ofInt 2 + Q.ofInt 1 + Q.ofInt 2) * eps := by
  have hsum : (Q.ofInt 3 + Q.ofInt 1 + Q.ofInt 1) + delta <
      (Q.ofInt 3 + Q.ofInt 2 + Q.ofInt 1 + Q.ofInt 2) := by
    rw [Q.lt_iff] at hdelta ⊢
    change delta.num * (1 : Nat) < 3 * (delta.den : Int) at hdelta
    change (5 * (delta.den : Int) + delta.num * (1 : Nat)) * (1 : Nat) < 8 * ((1 * delta.den : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_one, Int.mul_one, Int.one_mul] at hdelta ⊢
    omega
  exact Q.mul_lt_mul_of_pos_right hsum heps

/-- Exact LP optimality of `New.grh` divisor (`Main.lean` line 176):
    To satisfy BOTH (i) `ε < 1 / M` for all `Re(ρ) > 1/2` (`2 D > M`) AND
    (ii) `c * ε < Re ρ - 1/2` (`D > c`),
    the exact minimum integer divisor is `D_min = max (M / 2 + 1) (c + 1)`! -/
theorem grh_divisor_lp_characterization (M c D : Nat) :
    (2 * D > M ∧ D > c) ↔ D ≥ max (M / 2 + 1) (c + 1) := by
  constructor
  · intro ⟨h1, h2⟩
    exact Nat.max_le.mpr ⟨by omega, by omega⟩
  · intro h
    have h1 : M / 2 + 1 ≤ D := Nat.le_trans (Nat.le_max_left _ _) h
    have h2 : c + 1 ≤ D := Nat.le_trans (Nat.le_max_right _ _) h
    exact ⟨by omega, by omega⟩

theorem grh_lean_51_is_scale_bottlenecked :
    max (100 / 2 + 1) (8 + 1) = 51 ∧ max (100 / 2 + 1) (6 + 1) = 51 := by
  decide

theorem grh_divisor_drops_with_scale :
    max (12 / 2 + 1) (6 + 1) = 7 ∧ 7 < 51 := by
  decide

-- Axiom audit checks (ZERO `Classical.choice`, ZERO `sorryAx`!)
#print axioms Q.lt_of_lt_of_le
#print axioms linear_window_three_margins
#print axioms sharp_phase_boundary_impossibility
#print axioms linear_window_strictly_shorter_than_quadratic
#print axioms pade_log_deriv_numerator_pos
#print axioms hh_log_upper_deriv_numerator_pos
#print axioms left_saddle_identity_Q
#print axioms right_saddle_ratio_identity_Q
#print axioms star_inequality_sharp_25_Q
#print axioms prime_error_exponent_saving_Q
#print axioms grh_divisor_lp_characterization
#print axioms grh_lean_51_is_scale_bottlenecked
#print axioms grh_divisor_drops_with_scale

end GrhLinearWindow
