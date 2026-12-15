{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SphereThroughNine where

-- All ten coordinates are read in the very same Ω-spectrum.
-- The compatibility theorem below also applies to longer sections.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Nat.Order using (_<_)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import StableStems.Range using (module Stem)
open import SpectrumCharts using (OmegaSpectrum; sphere≤; πˢ; from-base; from-stem;
  from-base-on-representative; above-cutoff)
import SpectrumCharts as Low
open import MuClassification using (Candidate)
open import SixClassification using (P)
open import SplitKernel using (Klein; e₁; e₂; a₁; a₂; a₃)
import EighthClassification as Eight
import NineClassification as Nine
import MooreToda
import MuReadout
import NineSpectrum as Products

section : OmegaSpectrum
section = sphere≤ 9

zeroth : GroupEquiv ℤGroup (πˢ 0 section)
zeroth = Low.zeroth 9

first : GroupEquiv (ℤGroup/ 2) (πˢ 1 section)
first = Low.first 8

second : GroupEquiv (ℤGroup/ 2) (πˢ 2 section)
second = Low.second 7

third : GroupEquiv (ℤGroup/ 24) (πˢ 3 section)
third = Low.third 6

fourth : isContr (fst (πˢ 4 section))
fourth = Low.fourth 5

fifth : isContr (fst (πˢ 5 section))
fifth = Low.fifth 4

sixth : GroupEquiv (ℤGroup/ 2) (πˢ 6 section)
sixth = Low.sixth 3

seventh : GroupEquiv (ℤGroup/ 240) (πˢ 7 section)
seventh = Low.seventh 2

eighth : GroupEquiv Klein (πˢ 8 section)
eighth = Eight.spectrum 1

ninth : Candidate → GroupEquiv P (πˢ 9 section)
ninth c = Nine.spectrum c 0

abstract
  classified : T.∥ GroupEquiv P (πˢ 9 section) ∥₁
  classified = Nine.in-spectrum 0

  above : (n : ℕ) → 9 < n → isContr (fst (πˢ n section))
  above n = above-cutoff n 9

  eta : fst (fst first) (1 , tt) ≡ Products.η
  eta = Low.first-at-one 8

  eta-square : fst (fst second) (1 , tt) ≡ Products.η²
  eta-square = Low.second-at-one 7

  nu : fst (fst third) (1 , tt) ≡ Products.ν
  nu = Low.third-at-one 6

  nu-square : fst (fst sixth) (1 , tt) ≡ Products.ν²
  nu-square = Low.sixth-at-one 3

  sigma : fst (fst seventh) (1 , tt) ≡ Products.σ
  sigma = Low.seventh-at-one 2

  nu-bar : fst (fst eighth) e₁ ≡ Products.ν̄
  nu-bar = cong (fst (fst (from-base 8 1))) Eight.first

  sigma-eta : fst (fst eighth) e₂ ≡ Products.σ·η
  sigma-eta = cong (fst (fst (from-base 8 1))) Eight.second

  nu-cube : (c : Candidate) → fst (fst (ninth c)) a₁ ≡ Products.νν².product Products.ν Products.ν²
  nu-cube c = Nine.cube c ∙ sym Products.ν·ν²

  sigma-eta-square : (c : Candidate) →
    fst (fst (ninth c)) a₂ ≡ Products.ση².product Products.σ Products.η²
  sigma-eta-square c = Nine.sigma c ∙ sym Products.sigma-eta-square

  moore : (c : Candidate) → fst (fst (ninth c)) a₃ ≡ fst (fst (from-base 9 0)) (Nine.μ c)
  moore = Nine.moore

  -- A coordinate can be read on S^(11+k) first or taken directly
  -- into the section through degree 9+k. This compares the two maps.
  compare : (c : Candidate) (k : ℕ) (v : fst P) →
    fst (fst (Nine.spectrum c k)) v ≡
    fst (fst (from-stem 9 k)) (fst (fst (Nine.ninth-stem c k)) v)
  compare c k v = natural (fst (fst (Nine.stable c)) v)
    where
    natural : (x : fst (Stem.G 9 0)) → fst (fst (from-base 9 k)) x ≡
      fst (fst (from-stem 9 k)) (fst (fst (Stem.stabilize 9 k)) x)
    natural = S.elim (λ _ → S.isSetPathImplicit) λ f →
      from-base-on-representative 9 k f
        ∙ cong (fst (fst (from-stem 9 k))) (sym (Stem.on-representative 9 f k))

  -- The third mark belongs to the Toda coset inside this same section.
  moore-bracket : (c : Candidate) → MuReadout.Represents (fst (fst (ninth c)) a₃)
  moore-bracket c = subst MuReadout.Represents (sym (moore c)) (MooreToda.in-spectrum c)
