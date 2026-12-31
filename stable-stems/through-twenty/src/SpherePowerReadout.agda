{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SpherePowerReadout where

-- A calibration in degree nine fixes the suspended value at a
-- product of a sphere class in degree 24 with a degree-two class.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.ZCohomology.Base
open import StemSeven.ReducedPowerLoops using (step)

private module HighPowerShift where
  -- Compare the 24 spherical suspensions with the 22-step construction
  -- starting at degree five. Grouping the steps prevents large unfoldings.

  open import Cubical.Data.Nat using (ℕ; suc; _+_)
  open import RaiseFirstPower using (down)
  open import SphericalReduction using (reduce; three)

  private
    opaque
      unfolding down reduce
      next : (k : ℕ) {T : Pointed₀} (f : coHomK-ptd (suc (suc (k + 1))) →∙ T) →
        reduce (suc k) 1 f ≡ reduce k 1 (step (suc (k + 1)) f)
      next k f = refl

      prev : (k : ℕ) {T : Pointed₀} (f : coHomK-ptd (6 + k) →∙ T) →
        three 2 (down k (step (5 + k) f)) ≡ three 2 (down (suc k) f)
      prev k f = refl

      shift0 : {T : Pointed₀} (f : coHomK-ptd 5 →∙ T) →
        reduce 3 1 f ≡ three 2 (down 0 f)
      shift0 f = refl

    abstract
      shift1 : {T : Pointed₀} (f : coHomK-ptd 6 →∙ T) → reduce 4 1 f ≡ three 2 (down 1 f)
      shift1 f = next 3 f ∙ shift0 (step 5 f) ∙ prev 0 f
      shift2 : {T : Pointed₀} (f : coHomK-ptd 7 →∙ T) → reduce 5 1 f ≡ three 2 (down 2 f)
      shift2 f = next 4 f ∙ shift1 (step 6 f) ∙ prev 1 f
      shift3 : {T : Pointed₀} (f : coHomK-ptd 8 →∙ T) → reduce 6 1 f ≡ three 2 (down 3 f)
      shift3 f = next 5 f ∙ shift2 (step 7 f) ∙ prev 2 f
      shift4 : {T : Pointed₀} (f : coHomK-ptd 9 →∙ T) → reduce 7 1 f ≡ three 2 (down 4 f)
      shift4 f = next 6 f ∙ shift3 (step 8 f) ∙ prev 3 f
      shift5 : {T : Pointed₀} (f : coHomK-ptd 10 →∙ T) → reduce 8 1 f ≡ three 2 (down 5 f)
      shift5 f = next 7 f ∙ shift4 (step 9 f) ∙ prev 4 f
      shift6 : {T : Pointed₀} (f : coHomK-ptd 11 →∙ T) → reduce 9 1 f ≡ three 2 (down 6 f)
      shift6 f = next 8 f ∙ shift5 (step 10 f) ∙ prev 5 f
      shift7 : {T : Pointed₀} (f : coHomK-ptd 12 →∙ T) → reduce 10 1 f ≡ three 2 (down 7 f)
      shift7 f = next 9 f ∙ shift6 (step 11 f) ∙ prev 6 f
      shift8 : {T : Pointed₀} (f : coHomK-ptd 13 →∙ T) → reduce 11 1 f ≡ three 2 (down 8 f)
      shift8 f = next 10 f ∙ shift7 (step 12 f) ∙ prev 7 f
      shift9 : {T : Pointed₀} (f : coHomK-ptd 14 →∙ T) → reduce 12 1 f ≡ three 2 (down 9 f)
      shift9 f = next 11 f ∙ shift8 (step 13 f) ∙ prev 8 f
      shift10 : {T : Pointed₀} (f : coHomK-ptd 15 →∙ T) → reduce 13 1 f ≡ three 2 (down 10 f)
      shift10 f = next 12 f ∙ shift9 (step 14 f) ∙ prev 9 f
      shift11 : {T : Pointed₀} (f : coHomK-ptd 16 →∙ T) → reduce 14 1 f ≡ three 2 (down 11 f)
      shift11 f = next 13 f ∙ shift10 (step 15 f) ∙ prev 10 f
      shift12 : {T : Pointed₀} (f : coHomK-ptd 17 →∙ T) → reduce 15 1 f ≡ three 2 (down 12 f)
      shift12 f = next 14 f ∙ shift11 (step 16 f) ∙ prev 11 f
      shift13 : {T : Pointed₀} (f : coHomK-ptd 18 →∙ T) → reduce 16 1 f ≡ three 2 (down 13 f)
      shift13 f = next 15 f ∙ shift12 (step 17 f) ∙ prev 12 f
      shift14 : {T : Pointed₀} (f : coHomK-ptd 19 →∙ T) → reduce 17 1 f ≡ three 2 (down 14 f)
      shift14 f = next 16 f ∙ shift13 (step 18 f) ∙ prev 13 f
      shift15 : {T : Pointed₀} (f : coHomK-ptd 20 →∙ T) → reduce 18 1 f ≡ three 2 (down 15 f)
      shift15 f = next 17 f ∙ shift14 (step 19 f) ∙ prev 14 f
      shift16 : {T : Pointed₀} (f : coHomK-ptd 21 →∙ T) → reduce 19 1 f ≡ three 2 (down 16 f)
      shift16 f = next 18 f ∙ shift15 (step 20 f) ∙ prev 15 f
      shift17 : {T : Pointed₀} (f : coHomK-ptd 22 →∙ T) → reduce 20 1 f ≡ three 2 (down 17 f)
      shift17 f = next 19 f ∙ shift16 (step 21 f) ∙ prev 16 f
      shift18 : {T : Pointed₀} (f : coHomK-ptd 23 →∙ T) → reduce 21 1 f ≡ three 2 (down 18 f)
      shift18 f = next 20 f ∙ shift17 (step 22 f) ∙ prev 17 f
      shift19 : {T : Pointed₀} (f : coHomK-ptd 24 →∙ T) → reduce 22 1 f ≡ three 2 (down 19 f)
      shift19 f = next 21 f ∙ shift18 (step 23 f) ∙ prev 18 f
      shift20 : {T : Pointed₀} (f : coHomK-ptd 25 →∙ T) → reduce 23 1 f ≡ three 2 (down 20 f)
      shift20 f = next 22 f ∙ shift19 (step 24 f) ∙ prev 19 f
      shift21 : {T : Pointed₀} (f : coHomK-ptd 26 →∙ T) → reduce 24 1 f ≡ three 2 (down 21 f)
      shift21 f = next 23 f ∙ shift20 (step 25 f) ∙ prev 20 f
  abstract
    shift22 : {T : Pointed₀} (f : coHomK-ptd 27 →∙ T) → reduce 24 1 (step 26 f) ≡ three 2 (down 22 f)
    shift22 f = shift21 (step 26 f) ∙ prev 21 f

open import Cubical.HITs.Sn using (S₊)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import StemSeven.LineCartan as Line using (pointed; inject; twocube)
open import StemSeven.ReducedPower using (ThreeLaw; module With)
open import SphericalReduction using (coefficient; three; descend; reduce)
open import TernaryCoefficientTower using (Coeff; module Coeff; iterate)
open import RaiseFirstPower using (down; Loops)
import StemSeven.SphericalCartan as S
import StemSeven.ReducedPowerLoops as R
import StemSeven.CubeReduction as Cube

module Initial (h : ThreeLaw) (T : Pointed₀) (a : Coeff 8 T)
  (r : Cube.Y →∙ T) (eq : r ∘∙ inject ≡ Coeff.op a)
  (u : coHomK-ptd 5 →∙ T) (e : u ≡ r ∘∙ With.p₅ h) where
  private module A = SphericalReduction.Calibration T a r eq

  abstract
    value : (x : coHomK 2) → fst (three 2 u) x ≡ fst A.Six.op (twocube x)
    value x = cong (λ z → fst (three 2 z) x) e
      ∙ cong (λ z → fst z x) (descend 2 r (With.p₅ h))
      ∙ cong (fst A.r₆) (R.On.value h x)
      ∙ cong (λ z → fst z (twocube x)) A.base

module Read (T : Pointed₀) (u : coHomK-ptd 26 →∙ Ω T)
  (v : coHomK-ptd 30 →∙ Ω T) (f : coHomK-ptd 27 →∙ T)
  (eq : u ≡ step 26 f) (w : coHomK-ptd 6 →∙ Loops 24 (Ω T))
  (p : reduce 24 5 v ≡ w)
  (q : (x : coHomK 2) → fst (three 2 (down 22 f)) x ≡ fst w (twocube x)) where
  private
    abstract
      value : (x : coHomK 2) → fst (reduce 24 1 u) x ≡ fst (reduce 24 5 v) (twocube x)
      value x = cong (λ z → fst (reduce 24 1 z) x) eq
        ∙ cong (λ z → fst z x) (HighPowerShift.shift22 f)
        ∙ q x ∙ cong (λ z → fst z (twocube x)) (sym p)

  abstract
    sphere : (a : S₊ 24) (x : coHomK 2) →
      fst u (S.cup 23 1 a x) ≡ fst v (S.cup 23 5 a (twocube x))
    sphere a x = SphericalReduction.compare 23 1 5 (Ω T) u v x (twocube x) (value x) a
