{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifteenSigma where

-- The two axes of π₈ under left multiplication by the marked σ.
-- For ν̄ shift the preceding bracket into the vanishing twelfth stem.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (_→∙_; _∘∙_; ∘∙-assoc)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'∘∙Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import StableStems.Range using (module Stem)
open import HigherStems.HopfPrimary using (ν; σ)
open import SuspensionComposition using (iterate; raise; module Post)
open import SuspendedEtaChain using (η₃)
open import SpectrumCharts using (G; class; from-base)
open SpectrumCharts.Products using (image)
open import ReadSuspensions using (on-map; on-class)
open import FifteenSpectrumSigns using (module SigmaLeft; module EtaRight; eta-sign)
open import SectionMarkings using (module At)
open import MarkedProducts using (ση)
import FifteenEta as Eta
import StableTodaLift as Lift
import NuBar as N
import HopfProducts as HP
import MarkedSigmaSquare as Square
import MarkedNullHopf as Null
import TodaIndeterminacy
import TwelfthStable
open ST using (∣_∣₂)
open IsGroupHom

octonionic = class 7 8 (σ 0)
private
  module A = GroupStr (snd (G 15 0))
  module L = Lift.Raise N.ν₁₀ N.η₁₃ N.ν₁₄ using (even)
  module Shift = Lift.Shift (σ 8) (raise 12 9 14 N.ν₁₀)
    (raise 13 12 14 N.η₁₃) (raise 16 13 14 N.ν₁₄) using (kill)
  module B = TodaIndeterminacy.Spheres N.ν₁₀ N.η₁₃ N.ν₁₄ using (agree)

  abstract
    null : ∣ σ 8 ∘∙ raise 12 9 14 N.ν₁₀ ∣₂ ≡ 1π' 27
    null = cong (fst (π'∘∙Hom 26 (σ 8))) (sym (on-map 12 9 14 N.ν₁₀)
        ∙ cong (fst (iterate 21 18 5)) (Stem.on-representative 3 (ν 0) 14))
      ∙ sym (Post.natural 21 18 11 (σ 3) 5 ∣ ν 14 ∣₂)
      ∙ cong (fst (iterate 21 11 5)) Null.full ∙ pres1 (snd (iterate 21 11 5))

    killed : fst (π'∘∙Hom 31 (σ 8)) (fst (iterate 17 9 14) N.ν̄) ≡ 1π' 32
    killed = Shift.kill (isConnectedSubtr 3 15 (sphereConnected 17)) null
      (λ x _ → isContr→isProp (TwelfthStable.stable 3) x _)
      _ (L.even 7 N.ν̄ (transport (B.agree N.ν̄) N.member))

post = π'∘∙Hom 31 (σ 8)

abstract
  evaluate : (x : fst (Stem.G 8 0)) → SigmaLeft.product octonionic (image 8 7 x)
    ≡ image 15 0 (fst post (fst (iterate 17 9 14) x))
  evaluate = ST.elim (λ _ → isProp→isSet (A.is-set _ _)) λ g →
    SigmaLeft.evaluate octonionic (class 8 7 g) (σ 8) (raise 17 9 13 g)
      (cong (fst (iterate 15 8 8)) (At.base 7 8 ∣ σ 0 ∣₂) ∙ Stem.on-representative 7 (σ 0) 8)
      (on-class 17 9 13 (from-base 8 7) g)
    ∙ cong (image 15 0) (cong (fst post) (sym (on-map 17 9 14 g)))

  sigma-bar : SigmaLeft.product octonionic (image 8 7 N.ν̄) ≡ A.1g
  sigma-bar = evaluate N.ν̄ ∙ cong (image 15 0) killed ∙ pres1 (snd (from-base 15 0))

  -- Reassociate at S¹⁷, keeping the suspension on the second factor.
  sigma-eta : SigmaLeft.product octonionic (image 8 7 ση) ≡ image 15 0 Eta.ησ²
  sigma-eta = evaluate ση
    ∙ cong (image 15 0) (cong (fst post)
       (Post.natural 17 16 9 (σ 1) 14 ∣ HP.η₁₇ ∣₂
        ∙ cong (fst (π'∘∙Hom 31 s)) (on-map 17 16 14 HP.η₁₇))
      ∙ cong ∣_∣₂ (sym (∘∙-assoc (σ 8) s (raise 17 16 14 HP.η₁₇))))
    ∙ sym (EtaRight.evaluate (image 14 1 Square.value) Eta.hopf (σ 8 ∘∙ s) g
      (cong (fst (iterate 29 15 1)) (At.base 14 1 Square.value)
        ∙ Square.stabilizes 1 ∙ sym Square.marked-product-one
        ∙ cong (fst (π'∘∙Hom 30 (σ 8))) (sym (Stem.on-representative 7 (σ 0) 15)
          ∙ on-map 16 9 14 (σ 1)))
      (cong (fst (iterate 3 2 27)) (At.base 1 14 ∣ η₃ ∣₂)
        ∙ cong (fst (iterate 17 16 13)) (Stem.on-representative 1 η₃ 14)
        ∙ on-map 17 16 13 HP.η₁₇))
    ∙ eta-sign Eta.hopf (image 14 1 Square.value) ∙ Eta.square
    where
    s : S₊∙ 31 →∙ S₊∙ 24
    s = raise 16 9 14 (σ 1)
    g : S₊∙ 31 →∙ S₊∙ 30
    g = raise 17 16 13 HP.η₁₇
