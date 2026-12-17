{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SphereThroughTen where

-- The eleven groups of one truncated sphere spectrum. In degree nine
-- the choice of a Moore representative changes the basis. Its product
-- with η, and hence the degree-ten equivalence, is independent of it.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order using (_<_)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; IsGroupHom)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ/2-elim)
open import SpectrumCharts using (OmegaSpectrum; sphere≤; πˢ; from-base; above-cutoff)
import SpectrumCharts as Low
open import MuClassification using (Candidate)
open import SixClassification using (P)
open import SplitKernel using (Klein; C₂; a₃)
import EighthClassification as Eight
import NineClassification as Nine
import TenthComplete
import TenthSpectrumEta
import TenthSpectrumBeta
import MarkedNullHopf as Hopf

module Ten where
  open TenthComplete public
module Lower = Ten.Lower
module Five = Ten.Five
module Seven = Ten.Seven
module Eta = TenthSpectrumEta.At 0
module Beta = TenthSpectrumBeta.At 0

section : OmegaSpectrum
section = sphere≤ 10

zeroth : GroupEquiv ℤGroup (πˢ 0 section)
zeroth = Low.zeroth 10

first : GroupEquiv (ℤGroup/ 2) (πˢ 1 section)
first = Low.first 9

second : GroupEquiv (ℤGroup/ 2) (πˢ 2 section)
second = Low.second 8

third : GroupEquiv (ℤGroup/ 24) (πˢ 3 section)
third = Low.third 7

fourth : isContr (fst (πˢ 4 section))
fourth = Low.fourth 6

fifth : isContr (fst (πˢ 5 section))
fifth = Low.fifth 5

sixth : GroupEquiv (ℤGroup/ 2) (πˢ 6 section)
sixth = Low.sixth 4

seventh : GroupEquiv (ℤGroup/ 240) (πˢ 7 section)
seventh = Low.seventh 3

eighth : GroupEquiv Klein (πˢ 8 section)
eighth = Eight.spectrum 2

ninth : Candidate → GroupEquiv P (πˢ 9 section)
ninth c = Nine.spectrum c 1

tenth : GroupEquiv (ℤGroup/ 6) (πˢ 10 section)
tenth = Ten.spectrum 0

private
  module A = GroupStr (snd (πˢ 10 section))
  image = fst (fst (from-base 10 0))

-- Multiplication by η from degree nine has coordinate 3k modulo 6
-- on (i,j,k). The other two generators are in its kernel.
times-three : fst C₂ → fst (ℤGroup/ 6)
times-three = ℤ/2-elim {A = λ _ → fst (ℤGroup/ 6)} (0 , tt) (3 , tt)

abstract
  classified : T.∥ GroupEquiv P (πˢ 9 section) ∥₁
  classified = Nine.in-spectrum 1

  above : (n : ℕ) → 10 < n → isContr (fst (πˢ n section))
  above n = above-cutoff n 10

  moore : (c : Candidate) → fst (fst (ninth c)) a₃ ≡ Eta.μ c
  moore c = cong (fst (fst (from-base 9 1))) (Nine.third c)

  generator : (c : Candidate) → fst (fst tenth) (1 , tt) ≡
    Eta.product (Eta.μ c) Eta.η A.· Beta.β₁
  generator c = Ten.Spectrum.residue-one 0 ∙ cong (A._· Beta.β₁) (sym (Eta.μ·η c))

  mu-eta : (c : Candidate) →
    fst (fst tenth) (3 , tt) ≡ Eta.product (Eta.μ c) Eta.η
  mu-eta c = Ten.Spectrum.residue-three 0 ∙ sym (Eta.μ·η c)

  beta : fst (fst tenth) (4 , tt) ≡ Beta.β₁
  beta = Ten.Spectrum.residue-four 0

  bracket : (x : fst (πˢ 10 section)) → Beta.Member x → fst (fst tenth) (4 , tt) ≡ x
  bracket x p = beta ∙ Beta.unique x p

  eta-action : (c : Candidate) (v : fst P) →
    Eta.product (fst (fst (ninth c)) v) Eta.η ≡ fst (fst tenth) (times-three (snd (snd v)))
  eta-action c v = Eta.action (fst (fst (Nine.stable c)) v)
    ∙ cong image (Plane.action v) ∙ identify (snd (snd v))
    where
    module Plane = Hopf.Eta.Plane c
    identify : (b : fst C₂) → image (Plane.read b) ≡ fst (fst tenth) (times-three b)
    identify = ℤ/2-elim {A = λ b → image (Plane.read b) ≡ fst (fst tenth) (times-three b)}
      (IsGroupHom.pres1 (snd (from-base 10 0)) ∙ sym (IsGroupHom.pres1 (snd tenth)))
      (sym (Ten.Spectrum.residue-three 0))
