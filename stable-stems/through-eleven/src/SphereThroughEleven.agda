{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SphereThroughEleven where

-- All twelve groups of the sphere spectrum through degree eleven.
-- Keep the choices for the ninth and eleventh charts explicit.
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
import ElevenComplete
import ElevenCoordinates
import TenthSpectrumEta
import TenthSpectrumBeta
import MarkedNullHopf as Hopf

module Eleven where
  open ElevenComplete public
module Coordinates = ElevenCoordinates.At
module Ten where
  open TenthComplete public
module Lower = Ten.Lower
module Five = Ten.Five
module Seven = Ten.Seven
module Eta = TenthSpectrumEta.At 1
module Beta = TenthSpectrumBeta.At 1

section : OmegaSpectrum
section = sphere≤ 11

zeroth : GroupEquiv ℤGroup (πˢ 0 section)
zeroth = Low.zeroth 11

first : GroupEquiv (ℤGroup/ 2) (πˢ 1 section)
first = Low.first 10

second : GroupEquiv (ℤGroup/ 2) (πˢ 2 section)
second = Low.second 9

third : GroupEquiv (ℤGroup/ 24) (πˢ 3 section)
third = Low.third 8

fourth : isContr (fst (πˢ 4 section))
fourth = Low.fourth 7

fifth : isContr (fst (πˢ 5 section))
fifth = Low.fifth 6

sixth : GroupEquiv (ℤGroup/ 2) (πˢ 6 section)
sixth = Low.sixth 5

seventh : GroupEquiv (ℤGroup/ 240) (πˢ 7 section)
seventh = Low.seventh 4

eighth : GroupEquiv Klein (πˢ 8 section)
eighth = Eight.spectrum 3

ninth : Candidate → GroupEquiv P (πˢ 9 section)
ninth c = Nine.spectrum c 2

tenth : GroupEquiv (ℤGroup/ 6) (πˢ 10 section)
tenth = Ten.spectrum 1

eleventh : Eleven.Candidate → Eleven.Root → GroupEquiv (ℤGroup/ 504) (πˢ 11 section)
eleventh = Eleven.Spectrum.marked 0

abstract
  cyclic : T.∥ GroupEquiv (ℤGroup/ 504) (πˢ 11 section) ∥₁
  cyclic = Eleven.Spectrum.cyclic 0

  at-one : (d : Eleven.Candidate) (w : Eleven.Root) →
    fst (fst (eleventh d w)) (1 , tt) ≡ fst (fst (from-base 11 0)) (Eleven.generator d w)
  at-one = Eleven.Spectrum.at-one 0

  mu-eta-square : (d : Eleven.Candidate) (w : Eleven.Root) →
    fst (fst (eleventh d w)) (252 , tt) ≡ fst (fst (from-base 11 0)) Eleven.Two.μη²
  mu-eta-square d w = cong (fst (fst (from-base 11 0))) (Coordinates.half d w)

private
  module A = GroupStr (snd (πˢ 10 section))
  image = fst (fst (from-base 10 1))

-- Multiplication by η from degree nine has coordinate 3k modulo 6
-- on (i,j,k). The other two generators are in its kernel.
times-three : fst C₂ → fst (ℤGroup/ 6)
times-three = ℤ/2-elim {A = λ _ → fst (ℤGroup/ 6)} (0 , tt) (3 , tt)

abstract
  classified : T.∥ GroupEquiv P (πˢ 9 section) ∥₁
  classified = Nine.in-spectrum 2

  above : (n : ℕ) → 11 < n → isContr (fst (πˢ n section))
  above n = above-cutoff n 11

  moore : (c : Candidate) → fst (fst (ninth c)) a₃ ≡ Eta.μ c
  moore c = cong (fst (fst (from-base 9 2))) (Nine.third c)

  generator : (c : Candidate) → fst (fst tenth) (1 , tt) ≡
    Eta.product (Eta.μ c) Eta.η A.· Beta.β₁
  generator c = Ten.Spectrum.residue-one 1 ∙ cong (A._· Beta.β₁) (sym (Eta.μ·η c))

  mu-eta : (c : Candidate) →
    fst (fst tenth) (3 , tt) ≡ Eta.product (Eta.μ c) Eta.η
  mu-eta c = Ten.Spectrum.residue-three 1 ∙ sym (Eta.μ·η c)

  beta : fst (fst tenth) (4 , tt) ≡ Beta.β₁
  beta = Ten.Spectrum.residue-four 1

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
      (IsGroupHom.pres1 (snd (from-base 10 1)) ∙ sym (IsGroupHom.pres1 (snd tenth)))
      (sym (Ten.Spectrum.residue-three 1))
