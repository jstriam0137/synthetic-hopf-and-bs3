{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SphericalCartanDetection where

-- For a spherical bottom class, the binomial coefficient detects
-- the corresponding square of the projective power.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import HopfInvariantOne.SteenrodSource.CupArithmetic
open import HopfInvariantOne.SteenrodSource.PowerArithmetic

private module SphericalCupCancellation where
  -- Repeated cup product with a variable projective generator is faithful.
  open import Cubical.Foundations.Transport
  open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
  open import Cubical.Homotopy.EilenbergMacLane.CupProduct using (1ₖ-⌣ₖ)
  open import HopfInvariantOne.Geometry.ProjectiveCupBasisRepresentatives using (rep)
  open import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Rings.RPinf using (+'-suc₁)
  open import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Steenrod.sum-temp2 using (⌣ₖ₂)
  open import HopfInvariantOne.SteenrodSource.CoefficientHorner
  open import SphericalPower
  open PlusBis

  subst-injective : (A : ℕ → Type₀) {n m : ℕ} (p : n ≡ m) (x y : A n) →
    subst A p x ≡ subst A p y → x ≡ y
  subst-injective A p x y h = sym (subst⁻Subst A p x) ∙ cong (subst⁻ A p) h ∙ subst⁻Subst A p y

  abstract
    step : (d : ℕ) (t : K 1) → mul 1 d t (rep d t) ≡ rep (suc d) t
    step d t = mul-source 1 d t (rep d t)
        ∙ cong (λ p → subst K p (⌣ₖ₂ {n = 1} {m = d} t (rep d t)))
          (isSetℕ _ _ (+'≡+ 1 d) (+'-suc₁ d))

    assoc : (d n : ℕ) (t : K 1) (y : K d) (x : K n) →
      mul 1 (d + n) t (mul d n y x) ≡ mul (suc d) n (mul 1 d t y) x
    assoc d n t y x = sym (degree-loop _ (+-assoc 1 d n) (mul 1 (d + n) t (mul d n y x)))
      ∙ fromPathP (mul-assoc 1 d n t y x)

    as-product : (d n : ℕ) (x : K n) (t : K 1) → iterate d n x t ≡ mul d n (rep d t) x
    as-product zero n x t = sym (mul-source 0 n (rep 0 t) x
      ∙ degree-loop n (+'≡+ 0 n) (⌣ₖ₂ {n = 0} {m = n} (rep 0 t) x) ∙ 1ₖ-⌣ₖ {G'' = ℤ/2Ring} n x)
    as-product (suc d) n x t = cong (mul 1 (d + n) t) (as-product d n x t)
      ∙ assoc d n t (rep d t) x
      ∙ cong (λ z → mul (suc d) n z x) (step d t)
    cancel : (d n : ℕ) (x : K n) → ((t : K 1) → iterate d n x t ≡ o _) → x ≡ o n
    cancel zero n x h = h (o 1)
    cancel (suc d) n x h = cancel d n x
      (funExt⁻ (universal-cup-cancel (d + n) (iterate d n x) (λ _ → o (d + n)) λ t →
        subst-injective K (+'≡+ 1 (d + n))
          (⌣ₖ₂ {n = 1} {m = d + n} t (iterate d n x t)) (⌣ₖ₂ {n = 1} {m = d + n} t (o _))
          (sym (mul-source 1 (d + n) t (iterate d n x t)) ∙ h t
            ∙ sym (mul-zero-right 1 (d + n) t)
            ∙ mul-source 1 (d + n) t (o _))))

open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import Cubical.HITs.Sn using (S₊)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.InitialCoordinateParity as Init
open import HopfInvariantOne.Geometry.ProjectiveCupBasisRepresentatives using (rep; represents)
open import HopfInvariantOne.Algebra.SteenrodMilnorProjectivePowers using (square-on-power)
open import HopfInvariantOne.SteenrodSource.CartanSquares
open import HopfInvariantOne.SteenrodSource.SqExtended
open import SphericalPower using (K; o; iterate)
open import Cubical.Foundations.GroupoidLaws using (lUnit)
import SphericalSquareCoefficients as Total
open import HopfInvariantOne.SteenrodSource.CoefficientWords using (C)
open SphericalCupCancellation using (as-product; cancel; subst-injective)
import SphericalCartan
import Cubical.Data.Nat.Order
open import Cubical.Data.Bool using (true)
open import HopfInvariantOne.Algebra.BooleanReflection using (choose₂)
open import HopfInvariantOne.Algebra.MilnorProjectiveScalars using (bit)
open import Cubical.Cohomology.EilenbergMacLane.Base using (subst-EM-0ₖ)

module Sphere (i : ℕ) where
  module A = Init.Sphere i
  open Total.At (suc i) using (n; m; square; spherical)
  b : S₊ n → K n
  b = A.I.fundamental .fst

  module At (r : ℕ) (odd : choose₂ n r ≡ true) where
    private
      d = n + r
      h : (Cubical.Data.Nat.Order._≤_ 0 r)
      h = r , +-zero r
      p = +-zero n
      e₀ = cartan-summand-degree n n r 0 h
      e : d + n ≡ m + r
      e = cong (d +_) (sym p) ∙ e₀

    abstract
      projective : T.∥ ((t : K 1) → Sq⁺ n r (rep n t) ≡ rep d t) ∥₁
      projective = T.map funExt⁻ (Iso.fun (ST.PathIdTrunc₀Iso
        {a = λ t → Sq⁺ n r (rep n t)} {b = rep d})
          (cong (ST.map (λ f t → Sq⁺ n r (f t))) (represents n)
            ∙ square-on-power n r ∙ cong (bit d) odd ∙ sym (represents d)))

      first : (s : S₊ n) (x : K n) →
        cartan-term n n r x (b s) 0 ≡ subst K e (mul d n (Sq⁺ n r x) (b s))
      first s x = cartan-term-below n n r x (b s) 0 h
        ∙ cong (λ z → subst K z (mul d (n + 0) (Sq⁺ n r x) (Sq⁺ n 0 (b s)))) (lUnit e₀)
        ∙ (λ j → subst K (cong (d +_) (λ l → p (j ∧ ~ l)) ∙ e₀)
            (mul d (p j) (Sq⁺ n r x) (C n (b s) (p j))))
        ∙ cong (subst K e) (cong (mul d n (Sq⁺ n r x)) (C-identity n (b s)))

      formula : T.∥ ((s : S₊ n) (t : K 1) →
        Sq⁺ m r (square (b s) t) ≡ subst K e (iterate d n (b s) t)) ∥₁
      formula = T.map2 (λ p q s t →
        cong (Sq⁺ m r) (p s t ∙ as-product n n (b s) t)
        ∙ fst q s (rep n t) ∙ first s (rep n t)
        ∙ cong (subst K e) (cong (λ x → mul d n x (b s)) (snd q t) ∙ sym (as-product d n (b s) t)))
        (spherical b) (T.map2 _,_ (SphericalCartan.At.cartan n n r b) projective)

      detects : ((s : S₊ n) (t : K 1) → Sq⁺ m r (square (b s) t) ≡ o (m + r)) → ⊥
      detects z = T.rec isProp⊥ (λ p → A.fundamental-nonzero
        (cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM n) (funExt λ s →
          cancel d n (b s) λ t → subst-injective K e _ _
            (sym (p s t) ∙ z s t ∙ sym (subst-EM-0ₖ {G = ℤ/2} e)))))) formula
