{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourteenCoordinates where

-- The two coordinates H/2 and suspension split π₂₇(S¹⁴) before
-- identifying the thirteenth stable stem. The normalized section
-- is canonical, even though its desuspensions need not be unique.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Equiv using (invEq; secEq)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup; kerGroup≡)
open import FourteenParity using (A; H; first; first-invariant; absolute; module W; module Detect)
import FourteenHopf
import EvenHopfSplitting as Split

private
  include : GroupHom (kerGroup H) A
  include = fst , makeIsGroupHom (λ _ _ → refl)
  project = compGroupHom include W.E
  abstract
    inj : isInjective project
    inj (x , h) p = kerGroup≡ H (Detect.distinguishes x _
      h (IsGroupHom.pres1 (snd H)) (p ∙ sym (IsGroupHom.pres1 (snd W.E))))

    onto : isSurjective project
    onto y = T.map (λ { (v , t) → (fst first v , first-invariant v) , t })
      (FourteenHopf.double y)

  e : GroupEquiv (kerGroup H) W.GΣ
  e = BijectionIsoToGroupEquiv (bijIso project inj onto)

lift : GroupHom W.GΣ A
lift = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv e)) include

abstract
  section : (x : fst W.GΣ) → fst W.E (fst lift x) ≡ x
  section = secEq (fst e)

  lift-zero : (x : fst W.GΣ) → isInKer H (fst lift x)
  lift-zero x = snd (invEq (fst e) x)

private
  module J = Split.Split H W.E W.square absolute FourteenHopf.parity
    W.square-suspends-to-zero W.kernel→multiple lift section lift-zero

open J public using (half; twice-half; free; free-sign; free-H; free-E; unique;
  coordinates; free-point; section-point)
