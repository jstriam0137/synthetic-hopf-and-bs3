{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SphericalExtension where

-- A section of restriction along S⁸ → K(ℤ,8) for every
-- Eilenberg–Mac Lane target in degree at least eight.
-- Deloop the evaluation map, keeping its value on zero.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.HLevels hiding (extend)
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
open import Cubical.HITs.Sn using (S₊)
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected
open import HopfInvariantOne.SteenrodSource.Cubical.Homotopy.Connected using (isConnected→∙)
open import SyntheticGeometry.Cellular.HomotopyDimension using (sphere)
open import StemSeven.JamesDimension using (section-connectivity)
open import IntegralEightCell using (X; s)

module Into (k : ℕ) (Y : Pointed₀)
  (c : isConnected (k + 8) (typ Y)) (l : isOfHLevel (k + 9) (typ Y)) where
  private
    D : Pointed₀
    D = (S₊ 8 → typ Y) , λ _ → pt Y

    level : isOfHLevel 10 (D →∙ Y)
    level = isConnected→∙ {A = D} {B = Y} k 9
      (section-connectivity 8 (sphere 8) k (λ _ → typ Y) (λ _ → c)) l

    evaluate : X → D →∙ Y
    evaluate = Tr.rec level (λ a → (λ f → f a) , refl)

  extend : (S₊ 8 → typ Y) → X → typ Y
  extend f x = fst (evaluate x) f

  β : (f : S₊ 8 → typ Y) (a : S₊ 8) → extend f (s a) ≡ f a
  β f a = refl

  zero : (x : X) → extend (λ _ → pt Y) x ≡ pt Y
  zero x = snd (evaluate x)

module Loops (A Y : Pointed₀) (h : isHomogeneous Y)
  (c : isConnected 29 (typ Y)) (l : isOfHLevel 30 (typ Y)) where
  private
    module E = Into 20 (Ω Y) (isConnectedPath 28 c _ _) (isOfHLevelPath' 29 l _ _)
    M = A →∙ Y ∙

  extend : (S₊ 8 → typ (Ω M)) → X → typ (Ω M)
  fst (extend f x i) a = E.extend (λ b j → fst (f b j) a) x i
  snd (extend f x i) u = (cong (λ g → E.extend g x)
    (λ t b j → snd (f b j) t) ∙ E.zero x) u i

  abstract
    β : (f : S₊ 8 → typ (Ω M)) (a : S₊ 8) → extend f (s a) ≡ f a
    β f a = →∙Homogeneous≡Path {A∙ = A} {B∙ = Y} h (extend f (s a)) (f a) refl
