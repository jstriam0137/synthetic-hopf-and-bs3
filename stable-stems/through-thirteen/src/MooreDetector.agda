{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MooreDetector where

-- The first coordinate of the canonical splitting gives a binary
-- invariant already. It detects iση and iν̄, and vanishes on iε.
-- A second invariant only has to detect iε on this kernel.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (≡-×; Σ≡Prop)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using
  (makeIsGroupHom; invGroupEquiv; compGroupHom; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.Subgroup using (kerGroup; kerGroup≡)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import StableStems.Range using (module Stem)
open import SpectrumCharts using (from-base)
open SpectrumCharts.Products using (image)
open import SpectrumPairings using (read-class)
open import NineSpectrum using (module EtaRight; η)
open import NineSpectrumCone using (multiply)
open import MuClassification using (C₂; exists; module Charts)
open import NineGeometric using (A)
open import NineGeometricKernel using (b)
open import SplitKernel using (a₁; a₂)
open import Epsilon using (ε)
open import MooreEta using (H; eta)
open import MooreEtaIso using (entry; on-entry)
open import MooreLiftChoice using (split; module At)
import LowProducts as L
import NineProducts as P
import NineClassification
import NineSplitting as S
import NineDetector as D
import EighthClassification as Eight
open IsGroupHom

private
  module B = GroupStr (snd A)
  module X = GroupStr (snd H)
  module V = GroupStr (snd S.D)
  module F = GroupStr (snd C₂)
  o i : fst C₂
  o = 0 , tt
  i = 1 , tt
  f = fst S.stable
  e = fst split
  j = fst (from-base 9 0)

put = compGroupHom (GroupEquiv→GroupHom (from-base 8 1)) entry
iε = fst put ε
iν̄ = fst put Eight.ν̄
iση = fst put Eight.ση

private
  abstract
    right : (x : fst (Stem.G 8 0)) → fst multiply (image 8 1 x) ≡ image 9 0 (fst P.by-η x)
    right = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
      EtaRight.evaluate (image 8 1 ∣ g ∣₂) η (suspMap 17 g) (L.η 15)
        (read-class 8 1 1 g) (read-class 1 8 15 (L.η 0))

    product : (x : fst (Stem.G 8 0)) → fst eta (fst put x) ≡ fst P.by-η x
    product x = sym (retEq j (fst eta (fst put x)))
      ∙ cong (invEq j) (on-entry (image 8 1 x) ∙ right x) ∙ retEq j (fst P.by-η x)

abstract
  epsilon : fst e iε ≡ (o , b)
  epsilon = T.rec (V.is-set _ _) (λ c → cong (invEq f)
    (product ε ∙ sym (P.complex c) ∙ At.compare c a₂)
    ∙ retEq f _ ∙ ≡-× refl (Charts.mark (At.low c))) exists

  nubar : fst e iν̄ ≡ (i , B.1g)
  nubar = T.rec (V.is-set _ _) (λ c → cong (invEq f)
    (product Eight.ν̄ ∙ sym (P.quaternion c) ∙ At.compare c a₁)
    ∙ retEq f _ ∙ ≡-× refl (pres1 (snd (At.chart c)))) exists

  sigma : fst e iση ≡ (i , b)
  sigma = T.rec (V.is-set _ _) (λ c → cong (invEq f)
    (product Eight.ση ∙ sym (NineClassification.second c)
      ∙ At.compare c ((1 , tt) , (1 , tt) , (0 , tt)))
    ∙ retEq f _ ∙ ≡-× refl (Charts.mark (At.low c))) exists

test : GroupHom H C₂
fst test x = fst (fst e x)
snd test = makeIsGroupHom λ x y → cong fst (pres· (snd split) x y)

section : GroupHom A H
section = compGroupHom ((λ a → o , a) , makeIsGroupHom (λ _ _ → refl))
  (GroupEquiv→GroupHom (invGroupEquiv split))

abstract
  on-axis : fst section b ≡ iε
  on-axis = cong (invEq e) (sym epsilon) ∙ retEq e iε

  normalized : (x : fst A) → isInKer test (fst section x)
  normalized x = cong fst (secEq e (o , x))

to-detector : (d : GroupHom H C₂) → fst d iε ≡ i → D.Detector
to-detector d p = compGroupHom section d , cong (fst d) on-axis ∙ p

select : (d : GroupHom H C₂) → fst d iε ≡ i → D.Choice
select d p = D.Select.choice (to-detector d p)

Threshold = kerGroup test
axis : fst Threshold
axis = iε , cong fst epsilon

private
  into : fst A → fst Threshold
  into x = fst section x , normalized x

  back : fst Threshold → fst A
  back u = snd (fst e (fst u))

  abstract
    retract : (x : fst A) → back (into x) ≡ x
    retract x = cong snd (secEq e (o , x))

    covers : (u : fst Threshold) → into (back u) ≡ u
    covers (v , t) = kerGroup≡ test
      (cong (invEq e) (≡-× (sym t) refl) ∙ retEq e v)

kernel : GroupEquiv A Threshold
fst kernel = isoToEquiv (iso into back covers retract)
snd kernel = makeIsGroupHom λ x y → kerGroup≡ test (pres· (snd section) x y)

marked : fst (fst kernel) b ≡ axis
marked = kerGroup≡ test on-axis

on-kernel : (d : GroupHom Threshold C₂) → fst d axis ≡ i → D.Detector
on-kernel d p = compGroupHom (GroupEquiv→GroupHom kernel) d , cong (fst d) marked ∙ p
