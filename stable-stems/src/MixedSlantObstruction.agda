{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module MixedSlantObstruction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (typ)
open import Cubical.Data.Sum using (inl)
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn.Base using (S₊)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
import TorusSmallRestriction as Small
import TorusEulerSquare as Euler
import SignedProjectiveCube as O
import MixedProjectiveMapAxes as Axes
import MixedMarkedObstruction as Ob
import MixedSlant as S
import MixedSlantCalibration as Cal
import MixedSlantCoefficient as C
import MixedSphereFour as Four

private
  module SG = Ob.SG
  axis : SG.Signed (coHomFun 2 Ob.mark O.c) Ob.gen
  axis = SG.chain {a = coHomFun 2 Ob.mark O.c} {b = coHomFun 2 Axes.line Euler.c} {c = Ob.gen}
    (inl (naturality Euler.c)) Axes.line-signed
    where
    naturality : (v : coHom 2 (typ Small.BT)) →
      coHomFun 2 Ob.mark (coHomFun 2 O.f v) ≡ coHomFun 2 Axes.line v
    naturality = ST.elim (λ _ → ST.isSetPathImplicit) λ _ → refl

  sixteen = pos 16 ℤ[ Ob.H ]· Ob.gen

-- Pull the sign comparison back along the *same* marked sphere as in
-- the projective obstruction. Eliminate the mere choice only into ⊥.
module On (g : O.X → typ S.W) where
  private
    module Read = Ob.Test g
    restriction = coHomMorph 2 (λ z → g (Ob.mark z))
    slanted = fst restriction ST.∣ Cal.slant ∣₂

  obstruct : SG.Signed slanted sixteen → ⊥
  obstruct degree = PT.rec isProp⊥ (λ orientation → Read.obstruct axis
    (SG.chain {a = Read.top} {b = slanted} {c = sixteen}
      (SG.reverse {a = slanted} {b = Read.top}
        (SG.image restriction {a = ST.∣ Cal.slant ∣₂} {b = ST.∣ O.stable-class ∣₂} orientation))
      degree)) Cal.signed-class


-- Naturality is pointwise in the first variable. Verify it before
-- specializing to the slant class, so the cup coordinate stays opaque.
private
  restriction-law : (φ : typ S.W → coHomK 2)
    (h : S₊ 2 → O.X) (F : O.X × S₊ 2 → typ S.L) →
    coHomFun 2 (λ z → S.mixedVariation F (h z)) ST.∣ φ ∣₂ ≡
    ST.∣ (λ a → φ (S.mixedVariation (λ z → F (h (fst z) , snd z)) a)) ∣₂
  restriction-law φ h F = cong ST.∣_∣₂
    (funExt λ a → cong φ (S.mixedVariation-precompose F h a))

module Variation (F : O.X × S₊ 2 → typ S.L) where
  private
    f : S₊ 2 × S₊ 2 → typ S.L
    f z = F (Ob.mark (fst z) , snd z)
    module Measure = C.On Four.bottom f

  impossible : SG.Signed Measure.bottom sixteen → ⊥
  impossible p = On.obstruct (S.mixedVariation F)
    (SG.chain {a = coHomFun 2 (λ z → S.mixedVariation F (Ob.mark z)) ST.∣ Cal.slant ∣₂}
      {b = Measure.bottom} {c = sixteen}
      (inl (restriction-law Cal.slant Ob.mark F)) p)
