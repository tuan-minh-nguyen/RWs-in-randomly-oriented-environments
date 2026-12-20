module

public import OrientedLines.Discrete.SlabNorm

/-! # Numerical constants in the adjoint contraction. -/

@[expose] public section

namespace OrientedLines
/-- Numerical substitution of the rectangular Poincaré and cutoff constants.
The constant is independent of all lengths and coefficients. -/
theorem contraction_cutoff_constants {C C₀ u v w ρ : ℝ}
    (hC : 1≤C) (hC₀ : 1≤C₀) (hu : 0≤u) (hv : 0≤v) (hw : 0≤w)
    (hρ : 0≤ρ) (hρ₁ : ρ≤1) (hv' : v=ρ*w) :
    let H := 100*C*(1+3*C)*(C₀+1)
    12*C^2*(63*u^2+36*C₀*w^2)≤(H*(w+u))^2 ∧
    24*C^2*(63*u^2+36*C₀*v^2)+24*(C*(1+3*C))^2*ρ^2*(63*u^2+36*C₀*w^2)
      ≤(H*(v+u))^2 := by
  dsimp
  let A := C*(1+3*C)
  have hA : 0≤A := by dsimp [A]; positivity
  have hCA : C≤A := by dsimp [A]; nlinarith [sq_nonneg C]
  have hA' : C^2≤A^2 := pow_le_pow_left₀ (by linarith) hCA 2
  have hc : 0≤C₀ := by linarith
  have hc' : C₀≤(C₀+1)^2 := by nlinarith [sq_nonneg C₀]
  have h1 : 1≤(C₀+1)^2 := by nlinarith [sq_nonneg C₀]
  have hb (x y : ℝ) (hx : 0≤x) (hy : 0≤y) :
      63*x^2+36*C₀*y^2≤63*(C₀+1)^2*(x+y)^2 := by
    have hxx := mul_le_mul_of_nonneg_right h1 (sq_nonneg x)
    have hyy := mul_le_mul_of_nonneg_right hc' (sq_nonneg y)
    have hcross := mul_nonneg (sq_nonneg (C₀+1)) (mul_nonneg hx hy)
    have hnon := mul_nonneg hc (sq_nonneg y)
    nlinarith only [hxx,hyy,hcross,hnon]
  have hρsq : ρ^2≤1 := by nlinarith [mul_nonneg hρ (sub_nonneg.mpr hρ₁)]
  have hρυ : ρ^2*(63*u^2+36*C₀*w^2)≤63*u^2+36*C₀*v^2 := by
    have hh := mul_le_mul_of_nonneg_right hρsq (sq_nonneg u)
    rw [hv']
    nlinarith only [hh]
  constructor
  · calc
      _ ≤ 12*A^2*(63*u^2+36*C₀*w^2) := by gcongr
      _ ≤ 12*A^2*(63*(C₀+1)^2*(u+w)^2) :=
        mul_le_mul_of_nonneg_left (hb u w hu hw) (by positivity)
      _ ≤ (100*C*(1+3*C)*(C₀+1)*(w+u))^2 := by
        rw [show 100*C*(1+3*C)=100*A by dsimp [A]; ring]
        nlinarith only [mul_nonneg (sq_nonneg A) (mul_nonneg (sq_nonneg (C₀+1)) (sq_nonneg (w+u)))]
  · calc
      _ ≤ 24*A^2*(63*u^2+36*C₀*v^2)+24*A^2*(63*u^2+36*C₀*v^2) := by
        apply add_le_add
        · gcongr
        · change 24*A^2*ρ^2*(63*u^2+36*C₀*w^2)≤_
          rw [mul_assoc (24*A^2)]
          exact mul_le_mul_of_nonneg_left hρυ (by positivity)
      _ = 48*A^2*(63*u^2+36*C₀*v^2) := by ring
      _ ≤ 48*A^2*(63*(C₀+1)^2*(u+v)^2) :=
        mul_le_mul_of_nonneg_left (hb u v hu hv) (by positivity)
      _ ≤ (100*C*(1+3*C)*(C₀+1)*(v+u))^2 := by
        rw [show 100*C*(1+3*C)=100*A by dsimp [A]; ring]
        nlinarith only [mul_nonneg (sq_nonneg A) (mul_nonneg (sq_nonneg (C₀+1)) (sq_nonneg (v+u)))]


/-- Numerical estimate for the two error coefficients in (localflux). -/
theorem contraction_local_errors {H C ν K u v ρ D δ : ℝ}
    (hH : 0≤H) (hC : 0≤C) (hν : 0<ν) (hK : 0≤K) (hρ : 0≤ρ)
    (hu : u*D≤18*ρ*(ν+K)) (hv : v*D≤18*ρ*(ν+K)) (hδ : δ≤C*ρ) :
    ((H*u+H*(v+u))*D+18*K*δ)≤(54*H+18*C)*ρ*(ν+K) := by
  have h₁ := mul_le_mul_of_nonneg_left hu hH
  have h₂ := mul_le_mul_of_nonneg_left hv hH
  have h₃ := mul_le_mul_of_nonneg_left hδ (show 0≤18*K by positivity)
  have h₄ : 0≤C*ρ*ν := by positivity
  nlinarith only [h₁,h₂,h₃,h₄]

end OrientedLines
