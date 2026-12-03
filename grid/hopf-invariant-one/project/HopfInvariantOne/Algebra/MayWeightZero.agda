{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.MayWeightZero where

-- The only zero-weight Milnor monomial is the multiplicative unit.
-- Normalization kills it at positive cochain arity. Thus weight zero
-- contributes no positive-arity normalized associated-graded cochain,
-- and no class in positive cohomological degree, in any internal degree.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Nat.Properties using (snotz)
open import Cubical.Data.Nat.Order using (≤0→≡0)
open import Cubical.Data.Bool.Base using (Bool; true; false; _and_)
import Cubical.Data.Bool.Properties
open import Cubical.Data.List.Base using (List; []; _∷_)
import Cubical.Data.FinData.Base as Fin
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
import Cubical.HITs.FreeComMonoids.Base as FC
import Cubical.HITs.SetQuotients as SQ
import HopfInvariantOne.Algebra.MayBinaryFactorization as Factors
import HopfInvariantOne.Algebra.MayFiltration as Filtration
import HopfInvariantOne.Algebra.MilnorNormalizationBasis as Normal
import HopfInvariantOne.Algebra.MilnorNormalized as MN
import HopfInvariantOne.Algebra.MilnorBigraded as BG
import HopfInvariantOne.Algebra.MayBigraded as May
import HopfInvariantOne.Serre.HomologyEquivalence as Homology

module Monomials (n : ℕ) where
  private
    module F = Factors.Construction n
    no-cost : (l : List F.BinaryFactor) → F.sumCosts l ≡ 0 → F.productFactors l ≡ FC.ε
    no-cost [] eq = refl
    no-cost (((s , j) , t) ∷ l) eq = Empty.rec (snotz eq)

  weight-zero : (m : F.W.M.Monomial) → F.W.weight m ≡ 0 → m ≡ FC.ε
  weight-zero m eq = sym (F.binary-factorization m) ∙ no-cost (F.binaryFactors m) (F.weight-factorization m ∙ eq)

module AtPositive (q : ℕ) where
  private
    n = suc q
    module F = Filtration.Construction n
    module N = Normal.At n
    norm = Normal.normalMonomial n
    disjoint : (m : F.P.Monomial) → norm m and F.within 0 m ≡ false
    disjoint m = inspect (F.within 0 m) refl
      where
      inspect : (v : Bool) → F.within 0 m ≡ v → norm m and v ≡ false
      inspect false p = Cubical.Data.Bool.Properties.and-zeroʳ (norm m)
      inspect true p = cong (_and true) (cong norm (Monomials.weight-zero n m (≤0→≡0 (F.within-sound 0 m p))))

  raw-zero : (x : F.Filtered 0 .fst) → MN.Normalized n (x .fst) → x .fst ≡ F.R.0r
  raw-zero x normalized = sym (Normal.normal-fixed n (x .fst) normalized)
    ∙ cong (F.S.select norm .fst) (sym (F.Level.fixed 0 x))
    ∙ N.D.select-compose norm (F.within 0) (x .fst)
    ∙ N.D.select-cong (λ m → norm m and F.within 0 m) (λ _ → false) disjoint (x .fst)
    ∙ cong F.P.decode (F.S.S.select-none (F.P.encode .fst (x .fst)))

module InDegree (d : ℕ) where
  private
    module A = May.InDegree.Associated d
    module F = May.InDegree.Filtration d

  filtered-zero : (q : ℕ) (x : F.Filtered 0 (suc q) .fst)
    → x ≡ AbGroupStr.0g (F.Filtered 0 (suc q) .snd)
  filtered-zero q x = kerGroup≡ (F.discard 0 (suc q))
    (kerGroup≡ (BG.discard d (suc q)) (kerGroup≡ (MN.Normalized.tests (suc q))
      (AtPositive.raw-zero q (F.asFiltered 0 (suc q) .fst x) (MN.normal (suc q) (x .fst .fst)))))

  graded-zero : (q : ℕ) → isContr (A.Gr 0 (suc q) .fst)
  graded-zero q = A.Quotient.Qg.0g 0 (suc q) ,
    SQ.elimProp (λ x → A.Quotient.Qg.is-set 0 (suc q) _ _)
      (λ x → sym (cong (A.Quotient.class 0 (suc q)) (filtered-zero q x)))

  first-page-zero : (q : ℕ) → isContr (A.FirstPagePositive 0 q .fst)
  first-page-zero q = Homology.middle-contractible (A.complex 0 q) (graded-zero q)
