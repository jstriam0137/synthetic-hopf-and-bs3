{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.SphericalSquareCartan where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _∸_; +-zero; isSetℕ; inj-m+; snotz)
open import Cubical.Data.Nat.Order using (Dichotomyℕ; ¬-<-zero; zero-≤; _≤_; isProp≤)
open import Cubical.Data.Sum.Base using (inl; inr)
import Cubical.Data.Empty as Empty
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomRedGr; 0ₕ∙)
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
open import HopfInvariantOne.Geometry.EvaluationOperations using (zeroth-square)
open import HopfInvariantOne.Geometry.CupSuspensionEquivalence using (reduced-degree-map)
open import HopfInvariantOne.SteenrodSource.CartanSquares using (cartan-summand-degree)
import HopfInvariantOne.Geometry.ExternalSquareProduct as Cross
import HopfInvariantOne.Geometry.ReducedExternalCupLinearity as Bilinear
import HopfInvariantOne.Geometry.SphereInitialEMStage as Sphere
import HopfInvariantOne.Geometry.EMHomotopySupport as EM
import HopfInvariantOne.Continuation.GeometricSquareCartanTerms as Cartan

private
  starts-at-zero : (i : ℕ) → Dichotomyℕ 0 i ≡ inl zero-≤
  starts-at-zero zero = cong inl (isProp≤ {m = 0} {n = 0} _ _)
  starts-at-zero (suc i) = cong inl (isProp≤ {m = 0} {n = suc i} _ _)
  cast-zero : (Z : Pointed₀) {a b : ℕ} (p : a ≡ b) →
    reduced-degree-map {A = Z} p (0ₕ∙ a) ≡ 0ₕ∙ b
  cast-zero Z {a} {b} p = cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM b)
    (funExt λ _ → EM.Support.degree-map ℤ/2 p .snd))
  cast-refl : (Z : Pointed₀) (m : ℕ) (u : coHomRed m ℤ/2 Z) → reduced-degree-map refl u ≡ u
  cast-refl Z m = ST.elim (λ _ → ST.isSetPathImplicit) λ u → cong ST.∣_∣₂
    (cong (_∘∙ u) (EM.Support.degree-map-refl ℤ/2 m) ∙ →∙Homogeneous≡ (isHomogeneousEM m) refl)
  along : (X Y : Pointed₀) (n b d : ℕ) (x : coHomRed n ℤ/2 X) (y : coHomRed b ℤ/2 Y)
    {c : ℕ} (p : b ≡ c) (u : n + b ≡ d) (v : n + c ≡ d) →
    reduced-degree-map u (Cross.At.cross X Y n b x y) ≡
    reduced-degree-map v (Cross.At.cross X Y n c x (reduced-degree-map p y))
  along X Y n b d x y = J (λ c p → (u : n + b ≡ d) (v : n + c ≡ d) →
    reduced-degree-map u (Cross.At.cross X Y n b x y) ≡
    reduced-degree-map v (Cross.At.cross X Y n c x (reduced-degree-map p y))) λ u v →
    cong (λ z → reduced-degree-map z (Cross.At.cross X Y n b x y)) (isSetℕ _ _ u v)
    ∙ cong (λ z → reduced-degree-map v (Cross.At.cross X Y n b x z)) (sym (cast-refl Y b y))

module At (X : Pointed₀) (n m i : ℕ) where
  sphere = S₊∙ (suc m)
  private
    q = suc m
    d = (n + q) + i
    Z = X ⋀∙ sphere
    module C = Cartan.At X sphere n q i using (module On; formula)
    module G = AbGroupStr (coHomRedGr d ℤ/2 Z .snd)
    module S = Sphere.Initial m using (other-degree)
  degree : (n + i) + q ≡ d
  degree = solveℕ!
  module On (x : coHomRed n ℤ/2 X) (y : coHomRed q ℤ/2 sphere) where
    private
      module V = C.On x y using (term; partial; sum)
      kills : (j : ℕ) → V.term (suc j) ≡ G.0g
      kills j with Dichotomyℕ (suc j) i
      ... | inr _ = refl
      ... | inl le = cong (reduced-degree-map path)
        (cong (B.right-hom l .fst) (S.other-degree (m + suc j) unequal (SqRed⁺ q (suc j) y))
        ∙ IsGroupHom.pres1 (B.right-hom l .snd)) ∙ cast-zero Z path
        where
        path = cartan-summand-degree n q i (suc j) le
        module B = Bilinear.At X sphere (n + (i ∸ suc j)) (q + suc j) using (right-hom)
        l = SqRed⁺ n (i ∸ suc j) x
        unequal = λ (e : q + suc j ≡ q) → snotz (inj-m+ {m = q} (e ∙ sym (+-zero q)))
      first : (j : ℕ) → V.sum (suc j) ≡ V.term 0
      first zero = G.+IdR _
      first (suc j) = cong₂ G._+_ (kills j) (first j) ∙ G.+IdL _
      zero-term : V.term 0 ≡ V.partial 0 zero-≤
      zero-term = cong (C.On.select x y 0) (starts-at-zero i)
    abstract
      commutes : SqRed⁺ (n + q) i (Cross.At.cross X sphere n q x y) ≡
        reduced-degree-map degree (Cross.At.cross X sphere (n + i) q (SqRed⁺ n i x) y)
      commutes = C.formula x y ∙ first i ∙ zero-term
        ∙ along X sphere (n + i) (q + 0) d (SqRed⁺ n i x) (SqRed⁺ q 0 y)
            (+-zero q) (cartan-summand-degree n q i 0 zero-≤) degree
        ∙ cong (λ v → reduced-degree-map degree (Cross.At.cross X sphere (n + i) q (SqRed⁺ n i x) v))
            (zeroth-square q y)
