{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeLowerComplement where

-- Representatives for the low rotations. The third direction is
-- reduced modulo the null square. In the fourth direction the free
-- coefficient is kept, since the path itself can change that bit.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
open import AdamsTerms using (H; module At)
open IsGroupHom

open import PointwiseProbeNull using (module P)
open import TowerProbe using (G)
open import FibreBinaryBoundary using (scale)
import ProbeThirdSection as S
import ProbeProjectiveCoordinates as C
import BinaryAxisCorrection
open P using (project)

A = fst (H G 53)
B = fst (H G 54)
private module L = BinaryAxisCorrection.Along (H G 54) (At.red-two G 54) C.w C.s C.sw
module V = AbGroupStr (snd (H G 53))
module W = AbGroupStr (snd (H G 54))
shift₃ : A → A
shift₃ x = x V.+ S.normal x
shift₄ : B → B
shift₄ = L.move
Small : A → Type
Small x = coHomFun∙ 55 project (SqRed⁺ 53 2 x) ≡ 0ₕ∙ 55
Clear : B → Type
Clear x = fst C.s x ≡ false

Reduced₃ : A → Type
Reduced₃ x = S.normal x ≡ x
Reduced₄ : B → Type
Reduced₄ y = L.move y ≡ W.0g

abstract
  small : (x : A) → Small (shift₃ x)
  small = S.change
  clear : (y : B) → Clear (shift₄ y)
  clear = L.cleared

  reduce₃ : (x : A) → Reduced₃ (x V.+ shift₃ x)
  reduce₃ x = subst Reduced₃ (sym (V.+Assoc x x _ ∙ cong (V._+ S.normal x) (At.red-two G 53 x)
    ∙ V.+IdL _)) (S.stable x)
  reduce₄ : (x : B) → Reduced₄ (x W.+ shift₄ x)
  reduce₄ x = pres· (snd L.project) x (L.move x)
    ∙ cong (L.move x W.+_) (L.idempotent x) ∙ At.red-two G 54 _

  unique₃ : (x a : A) → Reduced₃ x → Reduced₃ (x V.+ a) → Small a → a ≡ V.0g
  unique₃ x a p q e = sym (V.+IdL a) ∙ cong (V._+ a) (sym (At.red-two G 53 x))
    ∙ sym (V.+Assoc x x a) ∙ cong (x V.+_) (sym path) ∙ At.red-two G 53 x
    where
    path : x ≡ x V.+ a
    path = S.fixed x (x V.+ a) p q (subst Small
      (sym (V.+Assoc _ _ _ ∙ cong (V._+ a) (At.red-two G 53 x) ∙ V.+IdL a)) e)

  drops : (b : Bool) → L.move (scale G 54 C.w b) ≡ W.0g
  drops false = pres1 (snd L.project)
  drops true = cong (λ i → C.w W.+ scale G 54 C.w i) C.sw ∙ At.red-two G 54 _

  unique₄ : (y d : B) (b : Bool) → Reduced₄ y → Reduced₄ (y W.+ (d W.+ scale G 54 C.w b)) →
    Clear d → d ≡ W.0g
  unique₄ y d b p q e = sym (pres· (snd L.project) y (d W.+ scale G 54 C.w b)
    ∙ cong₂ W._+_ p (pres· (snd L.project) d (scale G 54 C.w b)
      ∙ cong₂ W._+_ (L.fixes d e) (drops b) ∙ W.+IdR d) ∙ W.+IdL d) ∙ q
