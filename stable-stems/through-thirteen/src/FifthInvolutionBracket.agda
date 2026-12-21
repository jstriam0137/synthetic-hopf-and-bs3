{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifthInvolutionBracket where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (_≃_; invEq; secEq; retEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_; Σ≡Prop; ≡-×)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as S using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; isInjective)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import LowProducts using (η)
open import SuspensionComposition using (iterate)
open import HigherStems.ScalarComposition using (degree; target-degree)
open import HigherStems.SuspendedDegree using (ordinary-degree-class; suspended-degree-class)
open import HopfLiftDesuspension using (suspend-composite-at)
import StemSeven.EtaPre as Pre
open IsGroupHom

-- One left filling suffices. Right variation vanishes on S⁵
-- itself and the raised bracket detects a ninth-stem complement.
open import Cubical.Algebra.Group.Morphisms using (GroupHom)
open import FifthInvolution using (degree₂; Rep; Null; first; last; marked)
open import StableStems.Range using (module Stem)
open import FiveClassification using (A₅; A₄; E₄; onto; exponent)
open import NineDetector using (Choice)
open import ElevenToNine using (up; select)
import ElevenEtaBracket
import OctonionicInvolution
import ElevenEtaMiddle
import ElevenEtaRaise
import ElevenEtaShuffle
import NineSplitting as N
import HigherStems.Toda as Toda
import HigherStems.TodaNullVariation as V
import TodaPairRaise

left : GroupHom A₅ A₅
left = π'∘∙Hom 13 degree₂

opaque
  kills : (x : fst A₅) → isInKer left x
  kills x = T.rec (S.squash₂ _ _) (λ { (v , t) → cong (fst left) (sym t) ∙ gone v }) (onto x)
    where
    gone : (v : fst A₄) → isInKer left (fst E₄ v)
    gone = S.elim (λ _ → S.isSetPathImplicit) λ g → target-degree g 2 ∙ exponent _

module At (v : Rep) where
  g = fst v
  module B = Toda.Bracket degree₂ g (η 9)
  module Change = V.For degree₂ g (η 9)
  module Rise = TodaPairRaise.Twice degree₂ g (η 9)
    (degree 5 2) (suspMap 11 g) (η 10) (degree 6 2) OctonionicInvolution.a (η 11)

  opaque
    possible : T.∥ B.RightNull ∥₁
    possible = Iso.fun S.PathIdTrunc₀Iso (last v)

    constant : (p : Null v) (q r : B.RightNull) → B.value (p , q) ≡ B.value (p , r)
    constant p q r = Change.right-variation p q r (kills ∣ Change.right-difference q r ∣₂)

    detects : (x : fst A₅) → B.Member x → ¬ isInKer up (invEq (fst N.five) x)
    detects x h = ElevenEtaBracket.detects (fst (fst N.stable) (invEq (fst N.five) x))
      (subst ElevenEtaShuffle.J.R.InBracket
        (cong (fst (iterate 13 4 7)) (sym (secEq (fst N.five) x)))
        (ElevenEtaRaise.At.send OctonionicInvolution.a ElevenEtaMiddle.mark _
          (Rise.send (ordinary-degree-class 4 2) (cong ∣_∣₂ (Pre.With.to-normal g))
            (cong ∣_∣₂ (Pre.With.to-normal (η 9))) (ordinary-degree-class 5 2)
            (cong ∣_∣₂ (Pre.With.to-normal (suspMap 11 g))
              ∙ cong (fst (iterate 11 4 2)) (snd v) ∙ marked)
            (cong ∣_∣₂ (Pre.With.to-normal (η 10))) x h)))

  private
    choose : Null v → T.∥ B.RightNull ∥₁ → fst A₅
    choose p = T.rec→Set S.squash₂ (λ q → B.value (p , q)) (constant p)

  value : Null v → fst A₅
  value p = choose p possible

  opaque
    computes : (p : Null v) (q : B.RightNull) → value p ≡ B.value (p , q)
    computes p q = cong (choose p) (T.squash₁ possible T.∣ q ∣₁)

    member : (p : Null v) → B.Member (value p)
    member p = T.map (λ q → (p , q) , sym (computes p q)) possible

  complement : Null v → Choice
  complement p = select (invEq (fst N.five) (value p)) (detects _ (member p))
