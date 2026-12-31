{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourteenThirdComplete where

-- The corrected cubic lift from stem eleven supplies the ternary
-- generator. The Hopf fibrations determine S² and S⁴ at once.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; idGroupEquiv; GroupEquivDirProd)
open import ChosenCharts using (C; _⊕_; module All)
open import SuspensionComposition using (iterate)
open import StemSeven.Cyclic120 using (module Chart)
open import ThreeByThree using (send; Period)
open import UnstableClient using (quaternionic)
open import RimProjection using (complete)
open import ThirteenLow using (module Hopf)
open import ElevenThreePrimary using (Root; roots)
open import ThirdCubicDescent using (G)
open import ThirdCubicValue using (Element; module On; module Five; module Seven; module T₃)
open import ThirdCubicImage using (charts)
import ElevenThreePrimary as Z
import ElevenPrimary
import ElevenLower
import FourteenThirdIntegral as I

element : Root → Element
Element.ζ (element w) = Z.x w
Element.nine (element w) = ElevenPrimary.nine w
Element.full (element w) = Z.triple w
Element.five (element w) = Five.spans (Z.OnFive.chart w) (Z.x w) (Z.OnFive.at-one w)
Element.seven (element w) = Seven.spans (Z.OnSeven.marked w) _ (Z.OnSeven.one w)
Element.exponent (element w) = seven
  where
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; rUnitℤ·)
  open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
  open import Cubical.Algebra.Group.Morphisms using (GroupHom)
  open import Cubical.Foundations.Equiv using (invEq; secEq)
  open import Cubical.Data.Sigma using (≡-×)
  open import Cubical.Data.Nat using (ℕ; _·_)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import ThirdCubicBottom using (H)

  abstract
    even : (k : ℕ) (x : fst (C 2)) → Period (k · 2) (C 2) x
    even k x = multiply (C 2) x k 2 ∙ cong (pos k ℤ[ C 2 ]·_) (Chart.period 1 (C 2) idGroupEquiv x)
      ∙ rUnitℤ· (C 2) (pos k)
    both : (m : ℕ) → ((x : fst (C 2)) → Period m (C 2) x) →
      ((x : fst (C 504)) → Period m (C 504) x) → (x : fst H) → Period m H x
    both m f g x = subst (Period m H) (secEq (fst e) x)
      (send {n = m} (GroupEquiv→GroupHom e) a (≡-×
        (Cubical.Algebra.Group.ZAction.homPresℤ· p a (pos m) ∙ f _)
        (Cubical.Algebra.Group.ZAction.homPresℤ· q a (pos m) ∙ g _)))
      where
      open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
      e : GroupEquiv (C 2 ⊕ C 504) H
      e = All.eighteen-seven complete
      a : fst (C 2 ⊕ C 504)
      a = invEq (fst e) x
      p : GroupHom (C 2 ⊕ C 504) (C 2)
      p = fst , makeIsGroupHom (λ _ _ → refl)
      q : GroupHom (C 2 ⊕ C 504) (C 504)
      q = snd , makeIsGroupHom (λ _ _ → refl)
    seven : (x : fst H) → Period 504 H x
    seven = both 504 (even 252) (Chart.period 503 (C 504) idGroupEquiv)
Element.reduce (element w) = Z.OnFive.C.period
Element.reflect (element w) x t e = ElevenLower.reflect x t
  (cong (fst (iterate 16 5 7)) e ∙ IsGroupHom.pres1 (snd (iterate 16 5 7)))

module Mark (w : Root) = On charts (element w)
P = C 2 ⊕ C 3 ⊕ C 5

abstract
  ternary : T.∥ GroupEquiv (C 3) T₃.group ∥₁
  ternary = T.map Mark.chart roots

  seventeen-three : T.∥ GroupEquiv P G ∥₁
  seventeen-three = T.map2 (λ t g → compGroupEquiv
    (GroupEquivDirProd idGroupEquiv (GroupEquivDirProd t idGroupEquiv)) g) ternary I.seventeen-three

  seventeen-two : T.∥ GroupEquiv P (π'Gr 16 (S₊∙ 2)) ∥₁
  seventeen-two = T.map (λ e → compGroupEquiv e (Hopf.chart 14)) seventeen-three

  eighteen-four : T.∥ GroupEquiv ((C 2 ⊕ C 504) ⊕ P) (π'Gr 17 (S₊∙ 4)) ∥₁
  eighteen-four = T.map (λ e → compGroupEquiv
    (GroupEquivDirProd (All.eighteen-seven complete) e) (quaternionic 16)) seventeen-three
