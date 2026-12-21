{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module JamesFillingAction where

-- The two James cells on S⁴, specialized to the attaching
-- composites with the octonionic involution and α₁.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp using (north; south; merid)
import Cubical.HITs.Pushout as P
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Homotopy.Loopspace using (Ω)
open import SevenFibreHopf using (module Adj)
open import OctonionicInvolution using (a)
open import CubicJamesMap using (realize)
import StemSeven.JamesReading as J
import StemSeven.JamesFiniteNull as N
import FiveJames
import FiveCoextensionCell
import ElevenQuadratic as Q
import ElevenAttaching as R
import JamesFilling
module F = JamesFilling.InDegree 13
open F public using (X; Loop; module Adjuncts; module Y)
open F using (module Read; E)

module Quadratic where
  private
    module B = Read {typ J.stage} P.inr J.read-word FiveJames.bottom-unit
    module C = FiveCoextensionCell.Along a
    module M = F.AlongTwo a

  move : Q.Null → Loop → Q.Null
  move p r = p ∙ sym r

  opaque
    translate : (p : Q.Null) (r : Loop) →
      Q.With.x (p ∙ sym r) ≡ fst E ∣ Adjuncts.map r ∣₂ Y.· Q.With.x p
    translate p r = B.change r (C.Fill.lift p) (C.Fill.lift (p ∙ sym r)) (M.slide-map p r)

module Cubic where
  module C = F.AlongThree R.α
  open C public using (move)
  private
    f : C.D →∙ Ω (S₊∙ 5)
    f = realize , cong (λ z → fst z (pt J.stage)) N.read-agrees ∙ snd J.read-word
    module B = Read C.i f
      (λ x → cong (λ z → fst z (C.bottom x)) N.read-agrees ∙ FiveJames.bottom-unit x)
    module L = Adj (S₊∙ 4) 14
    opaque
      evaluates : (p : R.Null) → fst B.u ∣ C.y p ∣₂ ≡ R.With.x p
      evaluates p = cong (fst L.up) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _)
        (funExt (λ { north → refl ; south → refl ; (merid x k) → refl }))))

  opaque
    translate : (p : R.Null) (r : Loop) →
      R.With.x (move p r) ≡ fst E ∣ Adjuncts.map r ∣₂ Y.· R.With.x p
    translate p r = sym (evaluates (move p r)) ∙ B.change r (C.y p) _ (C.slide-map p r)
      ∙ cong (fst E ∣ Adjuncts.map r ∣₂ Y.·_) (evaluates p)
