{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.MilnorCohomologyProduct where

-- Ordered concatenation descends to the genuine normalized cobar
-- cohomology quotient in every pair of positive cohomological degrees.
-- The index of Cohomology⁺ is one less than the cohomological degree.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Transport using (subst⁻Subst)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc) renaming (_+_ to _+ℕ_)
import Cubical.Data.Nat.Properties as Nat
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetQuotients as SQ
import HopfInvariantOne.Comparison.Homology as HC
import HopfInvariantOne.Algebra.BilinearHomology as BH
import HopfInvariantOne.Algebra.MilnorNormalized as MN
import HopfInvariantOne.Algebra.MilnorNormalizedMultiplication as NM

module H (n : ℕ) = HC.Construction (MN.complex n)

Cohomology⁺ : ℕ → AbGroup ℓ-zero
Cohomology⁺ n = H.Homology n

d-transport : {n m : ℕ} (p : n ≡ m) (x : MN.N n .fst)
  → MN.d m .fst (subst (λ k → MN.N k .fst) p x)
    ≡ subst (λ k → MN.N k .fst) (cong suc p) (MN.d n .fst x)
d-transport p x = sym (fromPathP
  (λ i → MN.d (p i) .fst (subst-filler (λ k → MN.N k .fst) p x i)))

module Construction (n m : ℕ) where
  module A = H n
  module B = H m
  module T = H (n +ℕ suc m)

  cycleProduct : A.Cycles .fst → B.Cycles .fst → T.Cycles .fst
  cycleProduct x y = NM.product (suc n) (suc m) (x .fst) (y .fst) ,
    NM.product-closed (suc n) (suc m) (x .fst) (y .fst) (x .snd) (y .snd)

  leftCycleLinear : (y : B.Cycles .fst) → AbGroupHom A.Cycles T.Cycles
  leftCycleLinear y .fst x = cycleProduct x y
  leftCycleLinear y .snd = makeIsGroupHom λ x x' → T.cycle≡
    (IsGroupHom.pres· (NM.leftLinear (suc n) (suc m) (y .fst) .snd) (x .fst) (x' .fst))

  rightCycleLinear : (x : A.Cycles .fst) → AbGroupHom B.Cycles T.Cycles
  rightCycleLinear x .fst y = cycleProduct x y
  rightCycleLinear x .snd = makeIsGroupHom λ y y' → T.cycle≡
    (IsGroupHom.pres· (NM.rightLinear (suc n) (suc m) (x .fst) .snd) (y .fst) (y' .fst))

  leftBoundarySource : MN.N n .fst → B.Cycles .fst → MN.N (n +ℕ suc m) .fst
  leftBoundarySource a y = NM.product n (suc m) a (y .fst)

  left-boundary : (a : MN.N n .fst) (y : B.Cycles .fst)
    → T.boundaryHom .fst (leftBoundarySource a y) ≡ cycleProduct (A.boundaryHom .fst a) y
  left-boundary a y = T.cycle≡ (NM.with-right-cocycle n (suc m) a (y .fst) (y .snd))

  rightBoundarySource : A.Cycles .fst → MN.N m .fst → MN.N (n +ℕ suc m) .fst
  rightBoundarySource x b = subst (λ k → MN.N k .fst) (sym (Nat.+-suc n m))
    (NM.product (suc n) m (x .fst) b)

  right-boundary : (x : A.Cycles .fst) (b : MN.N m .fst)
    → T.boundaryHom .fst (rightBoundarySource x b) ≡ cycleProduct x (B.boundaryHom .fst b)
  right-boundary x b = T.cycle≡
    (d-transport (sym (Nat.+-suc n m)) (NM.product (suc n) m (x .fst) b)
     ∙ cong (subst (λ k → MN.N k .fst) (sym (cong suc (Nat.+-suc n m))))
         (NM.with-left-cocycle (suc n) m (x .fst) b (x .snd))
     ∙ subst⁻Subst (λ k → MN.N k .fst) (cong suc (Nat.+-suc n m))
         (NM.product (suc n) (suc m) (x .fst) (MN.d m .fst b)))

  pairing : BH.Pairing (MN.complex n) (MN.complex m) (MN.complex (n +ℕ suc m))
  pairing .BH.Pairing.pair = cycleProduct
  pairing .BH.Pairing.left-additive x x' y = T.cycle≡
    (IsGroupHom.pres· (NM.leftLinear (suc n) (suc m) (y .fst) .snd) (x .fst) (x' .fst))
  pairing .BH.Pairing.right-additive x y y' = T.cycle≡
    (IsGroupHom.pres· (NM.rightLinear (suc n) (suc m) (x .fst) .snd) (y .fst) (y' .fst))
  pairing .BH.Pairing.leftSource = leftBoundarySource
  pairing .BH.Pairing.rightSource = rightBoundarySource
  pairing .BH.Pairing.left-boundary = left-boundary
  pairing .BH.Pairing.right-boundary = right-boundary

  module Quotient = BH.Construction {a = MN.complex n} {b = MN.complex m}
    {t = MN.complex (n +ℕ suc m)} pairing
  open Quotient public using (product; class-product; additive-left; additive-right; leftLinear; rightLinear)

product : (n m : ℕ) → Cohomology⁺ n .fst → Cohomology⁺ m .fst → Cohomology⁺ (n +ℕ suc m) .fst
product = Construction.product
