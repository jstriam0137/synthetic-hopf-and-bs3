{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeFrontCapture where

-- Compute the rotation from the three middle paths alone. The
-- integral coordinate and all five upper nullhomotopies drop out
-- definitionally, even for an unpointed comparison on the cut.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Data.Nat using (_+_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_; ΣPathP)
open import HopfInvariantOne.Geometry.FiniteEMTower using (Observations)
open import HopfInvariantOne.Geometry.CircleSuspensionStability using (cup-loop-zero; cup-loop-equivalence)
open import StableProfiles using (P3)
open import TwentyRelativeDomain using (coordinates; module I)
open import ProbeRotationColumns using (M)
import MarkedLowStage

import ProbeMiddleCancellation as R

import ProbeMiddleRotation
import ProbeResidualSpace
open import Cubical.Homotopy.Connected using (isConnected)

module Over (X : Pointed₀) (o : Observations X (coordinates P3)) where
  open MarkedLowStage.Over X o using (low; cut; module C)
  open ProbeMiddleRotation.Over X o using (F; Middle; High; restore; rotate)
  open R.Along cup-loop-equivalence cup-loop-zero using (loop)
  middle : (y : typ C.next) → Middle (fst cut y)
  middle y = (λ j → snd y j (2 , tt)) , (λ j → snd y j (3 , tt)) , λ j → snd y j (4 , tt)
  move : {x y : typ F} → x ≡ y → Middle y → Middle x
  move p μ =
    (cong (fst (o (2 , tt))) (cong fst p) ∙ fst μ) ,
    (cong (fst (o (3 , tt))) (cong fst p) ∙ fst (snd μ)) ,
    (cong (fst (o (4 , tt))) (cong fst p) ∙ snd (snd μ))

  delta : {x : typ F} → Middle x → Middle x → typ M
  delta a b = loop 52 (fst a) (fst b) , loop 53 (fst (snd a)) (fst (snd b)) ,
    loop 54 (snd (snd a)) (snd (snd b))
  part : (y : typ C.next) (u : typ F) → fst cut y ≡ u → Middle u → typ M
  part y u p μ = delta {x = fst cut y} (move p μ) (middle y)

  private
    At : (y : typ C.next) (u : typ F) → fst cut y ≡ u → Type
    At y u p = (μ : Middle u) → Σ[ s ∈ typ I.Z ] Σ[ h ∈ High u s ]
      rotate (restore u μ s h) (part y u p μ) ≡ y
    abstract
      obtain : (y : typ C.next) → At y (fst cut y) refl
      obtain y μ = s , h , cong (rotate (restore (fst cut y) μ s h))
        (cong (λ w → delta {x = fst cut y} w (middle y)) same)
        ∙ ΣPathP (refl , D.cancel refl refl (λ i → refl))
        where
        s : typ I.Z
        s = snd (fst y)
        h : High (fst cut y) s
        h (i , t) j = snd y j (5 + i , t)
        same : move {x = fst cut y} refl μ ≡ μ
        same i = lUnit (fst μ) (~ i) , lUnit (fst (snd μ)) (~ i) , lUnit (snd (snd μ)) (~ i)
        module D = R.At (fst C.F.q (fst y)) (snd (restore (fst cut y) μ s h)) (snd y)

      capture : (y : typ C.next) (u : typ F) (e : fst cut y ≡ u) → At y u e
      capture y u e = J (At y) (obtain y) e

  module From (A : Pointed₀) (c : isConnected 61 (typ A)) (β : A →∙ F) where
    module V = ProbeResidualSpace.Over.From X o A c β using (Z; μ; ρ)
    turn : (y : typ C.next) (a : typ A) → fst cut y ≡ fst β a → typ M
    turn y a p = part y (fst β a) p (V.μ a)
    onto : (y : typ C.next) (a : typ A) (p : fst cut y ≡ fst β a) →
      Σ[ r ∈ V.Z × typ M ] V.ρ r ≡ y
    onto y a p = let u = capture y (fst β a) p (V.μ a) in
      ((a , fst u , fst (snd u)) , turn y a p) , snd (snd u)
