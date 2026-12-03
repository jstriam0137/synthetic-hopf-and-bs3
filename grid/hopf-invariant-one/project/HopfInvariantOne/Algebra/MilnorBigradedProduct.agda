{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.MilnorBigradedProduct where

-- A genuine bilinear cohomology product in exact internal degrees.
-- Forgetting internal degree is a chain map and preserves the product.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Transport using (subst⁻Subst)
open import Cubical.Data.Nat.Base using (ℕ; suc) renaming (_+_ to _+ℕ_)
import Cubical.Data.Nat.Properties as Nat
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
import Cubical.HITs.SetQuotients as SQ
import HopfInvariantOne.Comparison.Homology as HC
import HopfInvariantOne.Algebra.BilinearHomology as BH
import HopfInvariantOne.Algebra.MilnorNormalized as Normalized
import HopfInvariantOne.Algebra.MilnorCohomologyProduct as Ungraded
import HopfInvariantOne.Algebra.MilnorBigraded as BG
import HopfInvariantOne.Algebra.MilnorBigradedMultiplication as M

d-transport : (degree : ℕ) {n m : ℕ} (p : n ≡ m) (x : BG.N degree n .fst)
  → BG.d degree m .fst (subst (λ k → BG.N degree k .fst) p x)
    ≡ subst (λ k → BG.N degree k .fst) (cong suc p) (BG.d degree n .fst x)
d-transport degree p x = sym (fromPathP
  (λ i → BG.d degree (p i) .fst (subst-filler (λ k → BG.N degree k .fst) p x i)))

forgetChain : (degree n : ℕ) → HC.ChainMap (BG.complex degree n) (Normalized.complex n)
forgetChain degree n .HC.ChainMap.onIncoming = BG.include degree n
forgetChain degree n .HC.ChainMap.onMiddle = BG.include degree (suc n)
forgetChain degree n .HC.ChainMap.onOutgoing = BG.include degree (suc (suc n))
forgetChain degree n .HC.ChainMap.incoming-square = BG.d-underlying degree n
forgetChain degree n .HC.ChainMap.outgoing-square = BG.d-underlying degree (suc n)

module Forget (degree n : ℕ) = HC.Induced (forgetChain degree n)

forget : (degree n : ℕ) → AbGroupHom (BG.CohomologyPositive degree n) (Ungraded.Cohomology⁺ n)
forget degree n = Forget.onHomologyHom degree n

module Construction (degree degree' n m : ℕ) where
  module A = BG.Cohomology degree n
  module B = BG.Cohomology degree' m
  module T = BG.Cohomology (degree +ℕ degree') (n +ℕ suc m)

  cycleProduct : A.Cycles .fst → B.Cycles .fst → T.Cycles .fst
  cycleProduct x y = M.product degree degree' (suc n) (suc m) (x .fst) (y .fst) ,
    M.product-closed degree degree' (suc n) (suc m) (x .fst) (y .fst) (x .snd) (y .snd)

  leftCycleLinear : (y : B.Cycles .fst) → AbGroupHom A.Cycles T.Cycles
  leftCycleLinear y .fst x = cycleProduct x y
  leftCycleLinear y .snd = makeIsGroupHom λ x x' → T.cycle≡
    (IsGroupHom.pres· (M.leftLinear degree degree' (suc n) (suc m) (y .fst) .snd) (x .fst) (x' .fst))

  rightCycleLinear : (x : A.Cycles .fst) → AbGroupHom B.Cycles T.Cycles
  rightCycleLinear x .fst y = cycleProduct x y
  rightCycleLinear x .snd = makeIsGroupHom λ y y' → T.cycle≡
    (IsGroupHom.pres· (M.rightLinear degree degree' (suc n) (suc m) (x .fst) .snd) (y .fst) (y' .fst))

  leftBoundarySource : BG.N degree n .fst → B.Cycles .fst → BG.N (degree +ℕ degree') (n +ℕ suc m) .fst
  leftBoundarySource a y = M.product degree degree' n (suc m) a (y .fst)

  left-boundary : (a : BG.N degree n .fst) (y : B.Cycles .fst)
    → T.boundaryHom .fst (leftBoundarySource a y) ≡ cycleProduct (A.boundaryHom .fst a) y
  left-boundary a y = T.cycle≡ (M.with-right-cocycle degree degree' n (suc m) a (y .fst) (y .snd))

  rightBoundarySource : A.Cycles .fst → BG.N degree' m .fst → BG.N (degree +ℕ degree') (n +ℕ suc m) .fst
  rightBoundarySource x b = subst (λ k → BG.N (degree +ℕ degree') k .fst) (sym (Nat.+-suc n m))
    (M.product degree degree' (suc n) m (x .fst) b)

  right-boundary : (x : A.Cycles .fst) (b : BG.N degree' m .fst)
    → T.boundaryHom .fst (rightBoundarySource x b) ≡ cycleProduct x (B.boundaryHom .fst b)
  right-boundary x b = T.cycle≡
    (d-transport (degree +ℕ degree') (sym (Nat.+-suc n m)) (M.product degree degree' (suc n) m (x .fst) b)
     ∙ cong (subst (λ k → BG.N (degree +ℕ degree') k .fst) (sym (cong suc (Nat.+-suc n m))))
         (M.with-left-cocycle degree degree' (suc n) m (x .fst) b (x .snd))
     ∙ subst⁻Subst (λ k → BG.N (degree +ℕ degree') k .fst) (cong suc (Nat.+-suc n m))
         (M.product degree degree' (suc n) (suc m) (x .fst) (BG.d degree' m .fst b)))

  pairing : BH.Pairing (BG.complex degree n) (BG.complex degree' m)
    (BG.complex (degree +ℕ degree') (n +ℕ suc m))
  pairing .BH.Pairing.pair = cycleProduct
  pairing .BH.Pairing.left-additive x x' y = IsGroupHom.pres· (leftCycleLinear y .snd) x x'
  pairing .BH.Pairing.right-additive x y y' = IsGroupHom.pres· (rightCycleLinear x .snd) y y'
  pairing .BH.Pairing.leftSource = leftBoundarySource
  pairing .BH.Pairing.rightSource = rightBoundarySource
  pairing .BH.Pairing.left-boundary = left-boundary
  pairing .BH.Pairing.right-boundary = right-boundary

  module Quotient = BH.Construction {a = BG.complex degree n} {b = BG.complex degree' m}
    {t = BG.complex (degree +ℕ degree') (n +ℕ suc m)} pairing
  open Quotient public using (product; class-product; additive-left; additive-right; leftLinear; rightLinear)

  forget-product : (x : A.Homology .fst) (y : B.Homology .fst)
    → forget (degree +ℕ degree') (n +ℕ suc m) .fst (product x y)
      ≡ Ungraded.product n m (forget degree n .fst x) (forget degree' m .fst y)
  forget-product = SQ.elimProp2 (λ _ _ → Ungraded.H.Hg.is-set (n +ℕ suc m) _ _)
    (λ x y → cong (Ungraded.H.class (n +ℕ suc m)) (Ungraded.H.cycle≡ (n +ℕ suc m) refl))

product : (degree degree' n m : ℕ)
  → BG.CohomologyPositive degree n .fst → BG.CohomologyPositive degree' m .fst
  → BG.CohomologyPositive (degree +ℕ degree') (n +ℕ suc m) .fst
product = Construction.product
