{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.DegreeSixteenPrimitiveDetection where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_; isSetℕ; znots; snotz; _∸_)
import Cubical.Data.Empty
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (GroupHom≡; makeIsGroupHom)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomRedGr; coHomFun∙; 0ₕ∙)
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
open import HopfInvariantOne.Geometry.SteenrodExpressionEvaluation using (module DegreeTransport)
open import HopfInvariantOne.Geometry.SphereInitialEMStage using (module Initial)
open import HopfInvariantOne.Geometry.Degree16TwelveWordRead using (Index)
import HopfInvariantOne.Geometry.ReducedSquaresIntoTotal as Raw
import HopfInvariantOne.Geometry.StableReducedWordInclusion as Red
import HopfInvariantOne.Geometry.StableSyntheticCohomologyOperations as Stable
import HopfInvariantOne.Geometry.SphereAugmentationPrimitive as Primitive
import HopfInvariantOne.Algebra.BinaryBasisHomEquality as Equality
import HopfInvariantOne.Algebra.Degree16AdmissibleList as Cases
import HopfInvariantOne.Algebra.AdmissibleWords as W

private
  K = EM∙ ℤ/2 60
  fund = ST.∣ idfun∙ K ∣₂
  q = Initial.fundamental 59
  module P = Primitive.On q 74
  module R = Raw.At K using (reduced-word)
  module D = Red.At K using (module Data)
  module S = Stable.At 59 16 (43 , refl) using (Word; reduced; word; reduced-word)
  module H = Equality.At S.Word (coHomRedGr 76 ℤ/2 K) ℤ/2
  term = SqRed⁺ 60 16 fund
read : AbGroupHom P.Forms ℤ/2
read .fst f = f .fst .fst term
read .snd = makeIsGroupHom λ _ _ → refl

private
  strip : (p : 76 ≡ 76) (x : coHomRed 76 ℤ/2 K) → subst (λ d → coHomRed d ℤ/2 K) p x ≡ x
  strip p x = cong (λ e → subst (λ d → coHomRed d ℤ/2 K) e x) (isSetℕ 76 76 p refl) ∙ transportRefl x
  kills : (f : P.Forms .fst) (d i : ℕ) (x : coHomRed (suc d) ℤ/2 K) (p : d + suc i ≡ 75)
    (above : suc d ≡ 60 → Cubical.Data.Empty.⊥) → f .fst .fst (P.composite (d , i , p , x , Initial.other-degree 59 d above _)) ≡ AbGroupStr.0g (ℤ/2 .snd)
  kills f d i x p above = funExt⁻ (f .snd) (d , i , p , x , Initial.other-degree 59 d above _)

module Compare (f g : P.Forms .fst) (top : read .fst f ≡ read .fst g) where
  private
    open Index
    Eq : coHomRed 76 ℤ/2 K → Type₀
    Eq x = f .fst .fst x ≡ g .fst .fst x
    off : (d i : ℕ) (x : coHomRed (suc d) ℤ/2 K) (p : d + suc i ≡ 75) (h : suc d ≡ 60 → Cubical.Data.Empty.⊥) →
      Eq (P.composite (d , i , p , x , Initial.other-degree 59 d h _))
    off d i x p h = kills f d i x p h ∙ sym (kills g d i x p h)
    literal : (j : Index) (p : W.degree (Cases.literal j) ≡ 16) → Eq (D.Data.word 60 (Cases.literal j) fund 16 p)
    literal w9-4-2-1 p = subst Eq (DegreeTransport.degree-refl {X = K} (R.reduced-word 60 (Cases.literal w9-4-2-1) fund) ∙ sym (strip (Red.output-degree 60 (Cases.literal w9-4-2-1) ∙ cong (60 +_) p) (R.reduced-word 60 (Cases.literal w9-4-2-1) fund)))
      (off 66 8 (R.reduced-word 60 (4 ∷ 2 ∷ 1 ∷ []) fund) refl (λ e → snotz (cong (_∸ 60) e)))
    literal w10-4-2 p = subst Eq (DegreeTransport.degree-refl {X = K} (R.reduced-word 60 (Cases.literal w10-4-2) fund) ∙ sym (strip (Red.output-degree 60 (Cases.literal w10-4-2) ∙ cong (60 +_) p) (R.reduced-word 60 (Cases.literal w10-4-2) fund)))
      (off 65 9 (R.reduced-word 60 (4 ∷ 2 ∷ []) fund) refl (λ e → snotz (cong (_∸ 60) e)))
    literal w10-5-1 p = subst Eq (DegreeTransport.degree-refl {X = K} (R.reduced-word 60 (Cases.literal w10-5-1) fund) ∙ sym (strip (Red.output-degree 60 (Cases.literal w10-5-1) ∙ cong (60 +_) p) (R.reduced-word 60 (Cases.literal w10-5-1) fund)))
      (off 65 9 (R.reduced-word 60 (5 ∷ 1 ∷ []) fund) refl (λ e → snotz (cong (_∸ 60) e)))
    literal w11-4-1 p = subst Eq (DegreeTransport.degree-refl {X = K} (R.reduced-word 60 (Cases.literal w11-4-1) fund) ∙ sym (strip (Red.output-degree 60 (Cases.literal w11-4-1) ∙ cong (60 +_) p) (R.reduced-word 60 (Cases.literal w11-4-1) fund)))
      (off 64 10 (R.reduced-word 60 (4 ∷ 1 ∷ []) fund) refl (λ e → snotz (cong (_∸ 60) e)))
    literal w11-5 p = subst Eq (DegreeTransport.degree-refl {X = K} (R.reduced-word 60 (Cases.literal w11-5) fund) ∙ sym (strip (Red.output-degree 60 (Cases.literal w11-5) ∙ cong (60 +_) p) (R.reduced-word 60 (Cases.literal w11-5) fund)))
      (off 64 10 (R.reduced-word 60 (5 ∷ []) fund) refl (λ e → snotz (cong (_∸ 60) e)))
    literal w12-3-1 p = subst Eq (DegreeTransport.degree-refl {X = K} (R.reduced-word 60 (Cases.literal w12-3-1) fund) ∙ sym (strip (Red.output-degree 60 (Cases.literal w12-3-1) ∙ cong (60 +_) p) (R.reduced-word 60 (Cases.literal w12-3-1) fund)))
      (off 63 11 (R.reduced-word 60 (3 ∷ 1 ∷ []) fund) refl (λ e → snotz (cong (_∸ 60) e)))
    literal w12-4 p = subst Eq (DegreeTransport.degree-refl {X = K} (R.reduced-word 60 (Cases.literal w12-4) fund) ∙ sym (strip (Red.output-degree 60 (Cases.literal w12-4) ∙ cong (60 +_) p) (R.reduced-word 60 (Cases.literal w12-4) fund)))
      (off 63 11 (R.reduced-word 60 (4 ∷ []) fund) refl (λ e → snotz (cong (_∸ 60) e)))
    literal w13-2-1 p = subst Eq (DegreeTransport.degree-refl {X = K} (R.reduced-word 60 (Cases.literal w13-2-1) fund) ∙ sym (strip (Red.output-degree 60 (Cases.literal w13-2-1) ∙ cong (60 +_) p) (R.reduced-word 60 (Cases.literal w13-2-1) fund)))
      (off 62 12 (R.reduced-word 60 (2 ∷ 1 ∷ []) fund) refl (λ e → snotz (cong (_∸ 60) e)))
    literal w13-3 p = subst Eq (DegreeTransport.degree-refl {X = K} (R.reduced-word 60 (Cases.literal w13-3) fund) ∙ sym (strip (Red.output-degree 60 (Cases.literal w13-3) ∙ cong (60 +_) p) (R.reduced-word 60 (Cases.literal w13-3) fund)))
      (off 62 12 (R.reduced-word 60 (3 ∷ []) fund) refl (λ e → snotz (cong (_∸ 60) e)))
    literal w14-2 p = subst Eq (DegreeTransport.degree-refl {X = K} (R.reduced-word 60 (Cases.literal w14-2) fund) ∙ sym (strip (Red.output-degree 60 (Cases.literal w14-2) ∙ cong (60 +_) p) (R.reduced-word 60 (Cases.literal w14-2) fund)))
      (off 61 13 (R.reduced-word 60 (2 ∷ []) fund) refl (λ e → snotz (cong (_∸ 60) e)))
    literal w15-1 p = subst Eq (DegreeTransport.degree-refl {X = K} (R.reduced-word 60 (Cases.literal w15-1) fund) ∙ sym (strip (Red.output-degree 60 (Cases.literal w15-1) ∙ cong (60 +_) p) (R.reduced-word 60 (Cases.literal w15-1) fund)))
      (off 60 14 (R.reduced-word 60 (1 ∷ []) fund) refl (λ e → snotz (cong (_∸ 60) e)))
    literal w16 p = subst Eq (sym (strip (Red.output-degree 60 (Cases.literal w16) ∙ cong (60 +_) p) (R.reduced-word 60 (Cases.literal w16) fund))) top
    every : ∀ j → Eq (S.word j)
    every (w , a , p) with Cases.classify w a p
    ... | j , e = subst (λ v → (b : W.degree v ≡ 16) → Eq (D.Data.word 60 v fund 16 b)) e (literal j) p
  faithful : f ≡ g
  faithful = kerGroup≡ P.tests (GroupHom≡ (funExt (H.agree S.reduced S.word S.reduced-word (f .fst) (g .fst) every)))
