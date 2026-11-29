{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.FiniteExtensions.ClassWordDifference where

-- Difference of actual cohomology representatives and their literal
-- extension-word witnesses.  The base point correction includes the
-- cubical unit path; no strict concatenation law is used.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed.Base
open import Cubical.Data.Sigma
open import Cubical.Homotopy.Connected
open import Cubical.Algebra.Group.Base
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.EilenbergMacLane1 as EM
open import SyntheticGeometry.BS3.LowerGeometry.CentralExtensionData
open import SyntheticGeometry.BS3.LowerGeometry.DoubleLoopTransport
open import SyntheticGeometry.BS3.LowerGeometry.ClassExtensionMorphism
import SyntheticGeometry.BS3.LowerGeometry.ClassWordWitness as J
import SyntheticGeometry.BS3.LowerGeometry.ProductClassLift as P
import SyntheticGeometry.BS3.LowerGeometry.ExtensionWords as L
import SyntheticGeometry.BS3.FiniteExtensions.TwoGeneratorWord as W
import SyntheticGeometry.BS3.FiniteExtensions.DoubleDifference as D

module Difference {ℓG ℓI ℓZ : Level} (G : Group ℓG) (a c : G .fst)
  {I : Type ℓI} (words : I → W.Word)
  (relations : (i : I) → W.value G a c (words i) ≡ GroupStr.1g (G .snd))
  (Z : Pointed ℓZ) (level-Y : isOfHLevel 4 (pt Z ≡ pt Z))
  (connected-Y : isConnected 3 (pt Z ≡ pt Z)) where
  private
    Y : Pointed ℓZ
    Y = (pt Z ≡ pt Z) , refl
    BG : Pointed ℓG
    BG = EM.EM₁ G , EM.embase
    module Values = J.Witnesses G a c words Y level-Y
    module Diff = D.Difference (pt Z) level-Y connected-Y

  Classes = Values.Classes
  witness = Values.witness

  subtract : Classes → Classes → Classes
  subtract x y = ST.rec ST.isSetSetTrunc
    (λ f → ST.rec ST.isSetSetTrunc
      (λ h → ST.∣ (λ b → Diff.difference (f b , h b)) ∣₂) y) x

  private
    extension : (BG →∙ Y) → ExtensionData G (ℓ-max ℓG ℓZ) ℓZ
    extension f = FromClass.bundle G (typ Y) level-Y (f .fst)
    Realizer : (f : BG →∙ Y) → L.Lifts (extension f) a c
      → (I → Double (pt Y)) → Type (ℓ-max ℓI (ℓ-max ℓG ℓZ))
    Realizer f s u = (i : I) → Σ[ k ∈ Double (f .fst EM.embase) ]
      L.has s (words i) k × (carry (f .snd) k ≡ u i)

    representative : (f h : BG →∙ Y)
      (s : L.Lifts (extension f) a c) (t : L.Lifts (extension h) a c)
      (u v : I → Double (pt Y)) → Realizer f s u → Realizer h t v
      → witness (subtract ST.∣ f .fst ∣₂ ST.∣ h .fst ∣₂)
          (λ i → sym (u i) ∙ v i)
    representative f h s t u v hs ht = PT.map
      (λ { (l , hl) → result , refl , L.Image.image m l , λ i →
        let sk = hs i .fst
            tk = ht i .fst
            uv = Joint.combine sk tk
        in map-coeff m .fst uv ,
          L.Image.image-has m l (words i) uv
            (hl (words i) sk tk (relations i) (hs i .snd .fst) (ht i .snd .fst)) ,
          Diff.at (f .snd) (h .snd) sk tk
            ∙ cong₂ (λ x y → sym x ∙ y) (hs i .snd .snd) (ht i .snd .snd) })
      (Joint.joint-words a c s t)
      where
      pair : typ BG → typ Y × typ Y
      pair b = f .fst b , h .fst b
      level-pair = isOfHLevel× 4 level-Y level-Y
      m = Post.postcomposition G level-pair level-Y pair Diff.difference
      module Joint = P.Product G level-Y level-Y connected-Y connected-Y (f .fst) (h .fst)
      result : BG →∙ Y
      result = (λ b → Diff.difference (pair b)) ,
        (cong Diff.difference (λ i → f .snd i , h .snd i) ∙ Diff.unit)

  subtract-witness : (x y : Classes) (u v : I → Double (pt Y))
    → witness x u → witness y v
    → witness (subtract x y) (λ i → sym (u i) ∙ v i)
  subtract-witness x y u v hx hy = PT.rec PT.squash₁
    (λ { (f , qx , s , hs) → PT.rec PT.squash₁
      (λ { (h , qy , t , ht) →
        subst (λ z → witness z (λ i → sym (u i) ∙ v i))
          (cong₂ subtract qx qy) (representative f h s t u v hs ht) }) hy }) hx
