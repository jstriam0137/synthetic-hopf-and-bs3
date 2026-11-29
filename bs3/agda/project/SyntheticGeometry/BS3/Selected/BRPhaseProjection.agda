{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.BRPhaseProjection where

-- The common phase cancels in the complete projected BR join chart.
-- The ratio is the inverse of the selected multiplication's own right
-- translation, and the result is calibrated on every join meridian.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws
import Cubical.HITs.Susp as S
import Cubical.HITs.Join as J
import Cubical.HITs.Sn.Properties as Sn
open import SyntheticGeometry.BS3.Selected.Circle
import SyntheticGeometry.BS3.Selected.HopfProjection as Hopf

commute : (x y : C) → multiply x y ≡ multiply y x
commute x y = cong decode (Sn.commS¹ (encode x) (encode y))

swap-first : (a b c : C) → multiply a (multiply b c) ≡ multiply b (multiply a c)
swap-first a b c = sym (associate a b c)
  ∙ cong (λ t → multiply t c) (commute a b) ∙ associate b a c

interchange : (a b c d : C)
  → multiply (multiply a b) (multiply c d) ≡ multiply (multiply a c) (multiply b d)
interchange a b c d = associate a b (multiply c d)
  ∙ cong (multiply a) (swap-first b c d)
  ∙ sym (associate a c (multiply b d))

ratio : C → C → C
ratio = Hopf.Complex.longitude

ratio-scaled : (a b u v : C)
  → ratio (multiply a u) (multiply b v) ≡ multiply (multiply b (conjugate a)) (ratio u v)
ratio-scaled a b u v = isoFunInjective (equivToIso (Hopf.Complex.H.right (multiply a u))) _ _
  (secEq (Hopf.Complex.H.right (multiply a u)) (multiply b v) ∙ sym value)
  where
  left : multiply (multiply b (conjugate a)) a ≡ b
  left = associate b (conjugate a) a
    ∙ cong (multiply b) (conjugate-inverse a) ∙ unit-right b
  value : multiply (multiply (multiply b (conjugate a)) (ratio u v)) (multiply a u)
    ≡ multiply b v
  value = interchange (multiply b (conjugate a)) (ratio u v) a u
    ∙ cong₂ multiply left (secEq (Hopf.Complex.H.right u) v)

ratio-chart : (a b c u v : C)
  → ratio (multiply a (multiply c (negative u))) (multiply c (multiply v b))
    ≡ multiply (multiply b (conjugate a)) (ratio (negative u) v)
ratio-chart a b c u v = cong₂ ratio (swap-first a c (negative u))
    (cong (multiply c) (commute v b))
  ∙ ratio-scaled c c (multiply a (negative u)) (multiply b v)
  ∙ cong (λ t → multiply t (ratio (multiply a (negative u)) (multiply b v)))
    (commute c (conjugate c) ∙ conjugate-inverse c)
  ∙ unit-left (ratio (multiply a (negative u)) (multiply b v))
  ∙ ratio-scaled a b (negative u) v

normalize : (a b c : C) (x : J.join C C)
  → Hopf.Complex.picture
      (J.join→ (λ u → multiply a (multiply c (negative u)))
        (λ v → multiply c (multiply v b)) x)
    ≡ S.suspFun (multiply (multiply b (conjugate a)))
      (Hopf.Complex.picture (J.join→ negative (λ v → v) x))
normalize a b c (J.inl u) = refl
normalize a b c (J.inr v) = refl
normalize a b c (J.push u v i) j = S.merid (ratio-chart a b c u v j) i
