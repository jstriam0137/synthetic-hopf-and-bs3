{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifteenEta where

-- The first positive-degree product beyond 14. Multiplication by η
-- forgets the entire indeterminacy of the fourfold bracket for κ.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (_→∙_; _∘∙_; ∘∙-assoc)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'∘∙Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import StableStems.Range using (module Stem)
open import StableStems.ClassicalLow using (first)
open import StableStems.Vanishing using (fourth-stem)
open import StemSeven.Cyclic120 using (module Chart)
open import ThreeByThree using (send; Period)
open import SuspensionComposition using (iterate; raise; module Post)
open import SuspendedEtaChain using (η₃)
open import LowProducts using (ν)
open import SpectrumCharts using (G; class; from-base)
open SpectrumCharts.Products using (image)
open import SectionMarkings using (module At)
open import ReadSuspensions using (on-class)
open import FifteenSpectrumSigns using (module EtaLeft; module EtaRight; eta-sign)
open import FourteenthDescent using (Stable)
open import FourteenQuaternionicAxis using (νd)
open import KappaConstruction using (Kappa)
open import KappaIndependence using (residues)
import FourteenResidueImages
import StemSeven.EtaPre as Pre
import MarkedSigmaSquare as Square
import ElevenCanonicalTwo as D
open ST using (∣_∣₂)
open IsGroupHom

Target = Stem.G 15 0
η₁₇ = raise 3 2 14 η₃
hopf = class 1 14 η₃

product : GroupHom Stable Target
product = compGroupHom (iterate 29 15 2) (π'∘∙Hom 31 η₁₇)

private
  module A = Chart 1 (Stem.G 1 14) (first 14)
  module H = GroupStr (snd Target)
  module Y = GroupStr (snd (G 15 0))
  module Section = At 15 0
  module Input = At 14 1
  abstract
    two : (x : fst Stable) → Period 2 Target (fst product x)
    two = ST.elim (λ _ → isProp→isSet (H.is-set _ _)) λ f →
      send {n = 2} (Pre.With.At.by (raise 29 15 1 f) (S₊∙ 17)) ∣ η₁₇ ∣₂ (A.period _)

    -- Every class factoring through an element of stem three
    -- is killed, by associativity and vanishing of the fourth stem.
    blocked : (f : S₊∙ 19 →∙ S₊∙ 16) (x : π' 30 (S₊∙ 19)) →
      isInKer product (fst (π'∘∙Hom 29 f) x)
    blocked f = ST.elim (λ _ → isProp→isSet (H.is-set _ _)) λ g →
      cong (fst (π'∘∙Hom 31 η₁₇)) (Post.natural 29 18 15 f 2 ∣ g ∣₂)
      ∙ cong ∣_∣₂ (sym (∘∙-assoc η₁₇ (raise 18 15 2 f) (raise 29 18 2 g)))
      ∙ cong (fst (Pre.With.At.by (raise 29 18 1 g) (S₊∙ 17)))
        (isContr→isProp (fourth-stem 11) ∣ η₁₇ ∘∙ raise 18 15 2 f ∣₂ (1π' 21))
      ∙ pres1 (snd (Pre.With.At.by (raise 29 18 1 g) (S₊∙ 17)))

abstract
  period : (x : fst Stable) → Period 2 Target (fst product x)
  period = two

module Values = FourteenResidueImages.For product two
open Values public using (residual; on-kappa; square-axis; kappa-axis)
  renaming (κ-image to ηκ)

abstract
  kills-νd : isInKer product νd
  kills-νd = blocked (ν 11) (fst (iterate 23 12 6) D.d)

module Bound = Values.Kills kills-νd
open Bound public using (five; bound)

ησ² = fst product Square.value

abstract
  kappa-period : Period 2 Target ηκ
  kappa-period = send {n = 2} residual _ (cong (K.κ₂ R.·_) (R.·IdR _) ∙ R.·InvR _)
    where
    module R = GroupStr (snd residues)
    import KappaMark as K

  square-period : Period 2 Target ησ²
  square-period = two Square.value

  evaluate : (x : fst Stable) → EtaLeft.product hopf (image 14 1 x) ≡ image 15 0 (fst product x)
  evaluate = ST.elim (λ _ → isProp→isSet (Y.is-set _ _)) λ f →
    EtaLeft.evaluate hopf (class 14 1 f) η₁₇ (raise 29 15 1 f)
      (on-class 3 2 14 (from-base 1 14) η₃) (on-class 29 15 1 (from-base 14 1) f)

  square : EtaLeft.product hopf (image 14 1 Square.value) ≡ image 15 0 ησ²
  square = evaluate Square.value

  kappa : (x : fst Stable) → Kappa x → EtaLeft.product hopf (image 14 1 x) ≡ image 15 0 ηκ
  kappa x p = evaluate x ∙ cong (image 15 0) (on-kappa x p)

  kappa-right : (x : fst Stable) → Kappa x → EtaRight.product (image 14 1 x) hopf ≡ image 15 0 ηκ
  kappa-right x p = eta-sign hopf (image 14 1 x) ∙ kappa x p
