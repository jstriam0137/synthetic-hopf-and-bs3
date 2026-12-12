{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.NoOneSix where

open import Cubical.Foundations.Prelude
import Cubical.HITs.Truncation as Tr
open import HopfInvariantOne.SteenrodSource.CupArithmetic
open import StemSeven.CupIteration

private
  module CupSteps where
    -- Evaluate the cup on the spherical generator and iterate its
    -- meridian relation. The degree indices here are concrete because
    -- the two cup products use different definitions of addition.
    open import Cubical.Foundations.Pointed
    open import Cubical.HITs.S1 using (base; loop)
    open import Cubical.HITs.Sn using (S₊)
    open import Cubical.HITs.Susp using (north; south; merid)
    open import Cubical.ZCohomology.Base
    open import Cubical.ZCohomology.Properties using (Kn→ΩKn+1)
    open import Cubical.ZCohomology.RingStructure.CupProduct
    open import HopfInvariantOne.Geometry.CircleCupEquivalence using (cup-circle)
    open import HopfInvariantOne.Geometry.CircleSuspensionStability using (cup-loop)
    open import StemSeven.CupLoopProduct

    module At (y : coHomK 6) where
      b = red 5 y
      abstract
        step1 : (s : S₊ 1) → red 6 (_⌣ₖ_ {n = 1} {m = 6} Tr.∣ s ∣ₕ y) ≡ mul 1 6 (gen 0 s) b
        step1 base = sym (mul-zero-left 1 6 b)
        step1 (loop i) j = loop-filler (snd (cup-circle 6 b)) (cong (red 6) (Kn→ΩKn+1 6 y))
          (cong (fst (cup-circle 6 b)) loop) (link 5 y) j i

        step2 : (s : S₊ 2) → red 7 (_⌣ₖ_ {n = 2} {m = 6} Tr.∣ s ∣ₕ y) ≡ mul 2 6 (gen 1 s) b
        step2 north = sym (mul-zero-left 2 6 b)
        step2 south = sym (mul-zero-left 2 6 b)
        step2 (merid s i) j = loop-filler (snd (right 2 b))
          (cong (red 7) (Kn→ΩKn+1 7 (_⌣ₖ_ {n = 1} {m = 6} Tr.∣ s ∣ₕ y)))
          (cong (fst (right 2 b)) (cup-loop 1 (gen 0 s)))
          (link 6 (_⌣ₖ_ {n = 1} {m = 6} Tr.∣ s ∣ₕ y)
            ∙ cong (cup-loop 7) (step1 s) ∙ loop-right 1 (gen 0 s) b) j i

        step3 : (s : S₊ 3) → red 8 (_⌣ₖ_ {n = 3} {m = 6} Tr.∣ s ∣ₕ y) ≡ mul 3 6 (gen 2 s) b
        step3 north = sym (mul-zero-left 3 6 b)
        step3 south = sym (mul-zero-left 3 6 b)
        step3 (merid s i) j = loop-filler (snd (right 3 b))
          (cong (red 8) (Kn→ΩKn+1 8 (_⌣ₖ_ {n = 2} {m = 6} Tr.∣ s ∣ₕ y)))
          (cong (fst (right 3 b)) (cup-loop 2 (gen 1 s)))
          (link 7 (_⌣ₖ_ {n = 2} {m = 6} Tr.∣ s ∣ₕ y)
            ∙ cong (cup-loop 8) (step2 s) ∙ loop-right 2 (gen 1 s) b) j i

        step4 : (s : S₊ 4) → red 9 (_⌣ₖ_ {n = 4} {m = 6} Tr.∣ s ∣ₕ y) ≡ mul 4 6 (gen 3 s) b
        step4 north = sym (mul-zero-left 4 6 b)
        step4 south = sym (mul-zero-left 4 6 b)
        step4 (merid s i) j = loop-filler (snd (right 4 b))
          (cong (red 9) (Kn→ΩKn+1 9 (_⌣ₖ_ {n = 3} {m = 6} Tr.∣ s ∣ₕ y)))
          (cong (fst (right 4 b)) (cup-loop 3 (gen 2 s)))
          (link 8 (_⌣ₖ_ {n = 3} {m = 6} Tr.∣ s ∣ₕ y)
            ∙ cong (cup-loop 9) (step3 s) ∙ loop-right 3 (gen 2 s) b) j i

        step5 : (s : S₊ 5) → red 10 (_⌣ₖ_ {n = 5} {m = 6} Tr.∣ s ∣ₕ y) ≡ mul 5 6 (gen 4 s) b
        step5 north = sym (mul-zero-left 5 6 b)
        step5 south = sym (mul-zero-left 5 6 b)
        step5 (merid s i) j = loop-filler (snd (right 5 b))
          (cong (red 10) (Kn→ΩKn+1 10 (_⌣ₖ_ {n = 4} {m = 6} Tr.∣ s ∣ₕ y)))
          (cong (fst (right 5 b)) (cup-loop 4 (gen 3 s)))
          (link 9 (_⌣ₖ_ {n = 4} {m = 6} Tr.∣ s ∣ₕ y)
            ∙ cong (cup-loop 10) (step4 s) ∙ loop-right 4 (gen 3 s) b) j i

        step6 : (s : S₊ 6) → red 11 (_⌣ₖ_ {n = 6} {m = 6} Tr.∣ s ∣ₕ y) ≡ mul 6 6 (gen 5 s) b
        step6 north = sym (mul-zero-left 6 6 b)
        step6 south = sym (mul-zero-left 6 6 b)
        step6 (merid s i) j = loop-filler (snd (right 6 b))
          (cong (red 11) (Kn→ΩKn+1 11 (_⌣ₖ_ {n = 5} {m = 6} Tr.∣ s ∣ₕ y)))
          (cong (fst (right 6 b)) (cup-loop 5 (gen 4 s)))
          (link 10 (_⌣ₖ_ {n = 5} {m = 6} Tr.∣ s ∣ₕ y)
            ∙ cong (cup-loop 11) (step5 s) ∙ loop-right 5 (gen 4 s) b) j i

-- No map S¹¹ → S⁶ has Hopf invariant one.
open import Cubical.Data.Nat using (module PlusBis)
open import StemSeven.SixCupSphere using (L; H; module On)
open import StemSeven.SixParity using (NoOne; no-one; Even; even)
open import StemSeven.SquareTests using (Six)

l : L
l = red 5 , point 5
h : H
h = red 11 , point 11
module A = On l h

abstract
  test : A.Test
  test s t = CupSteps.At.step6 Tr.∣ t ∣ₕ s
    ∙ mul-source 6 6 (gen 5 s) (gen 5 t) ∙ degree-loop 12 (PlusBis.+'≡+ 6 6) _

  six : Six
  six = A.criterion (nonzero 11) test

  excludes : NoOne
  excludes = no-one six

  parity : Even
  parity = even excludes
