{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeRotationCalibration where

-- Intrinsic calibration of a rotated entry. The three conditions
-- are properties of the rotated map itself. This lets the mark
-- descend through a choice of rotation in a connected component.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool using (false)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; coHomHom∙; 0ₕ∙)
open import Cubical.HITs.SetTruncation using (∣_∣₂; squash₂)
import Cubical.HITs.PropositionalTruncation as T
open import PointwiseAdem using (E)
open import EMTrackTest using (module At; module F)
open import AdamsTerms using (H)
import R43FoldClasses as Classes
open IsGroupHom
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
import EMTrackMark as Marks
import Cubical.HITs.SetTruncation as ST
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import ProbeRotationColumns using (M; entry; expression; value)
open import ProbeWideMark using (W; character)
open import ProbeRotationMeasuredPath using (operation; represents)
open import SuspendedProjectiveClass using (K)
open import R43FoldClasses using (module D)
import ProbeRotationNormalization
import EMTrackTransport
import ProbeR43Calibrated

module R = Marks.Over.AtTest 58 W character
module S = At.On 58 W character
open At.D.On 58 W using (Track)
Tame : (W →∙ M) → Type
Tame v = (SqRed⁺ 53 2 (coHomFun∙ 53 v ∣ entry 3 ∣₂) ≡ 0ₕ∙ 55)
  × (coHomFun∙ 60 v value ≡ 0ₕ∙ 60)
  × ((x : fst (H M 59)) → fst character (coHomFun∙ 59 v x) ≡ false)

abstract
  property : (v : W →∙ M) → isProp (Tame v)
  property v = isProp× (squash₂ _ _) (isProp× (squash₂ _ _) (isPropΠ λ _ → F.is-set _ _))

  adjusted : (u : W →∙ M)
    (p : SqRed⁺ 52 1 (coHomFun∙ 52 u ∣ entry 2 ∣₂) ≡ 0ₕ∙ 53)
    (q : SqRed⁺ 53 2 (coHomFun∙ 53 u ∣ entry 3 ∣₂) ≡ 0ₕ∙ 55)
    (r : coHomFun∙ 60 u value ≡ 0ₕ∙ 60) → Tame (ProbeRotationNormalization.On.adjusted u)
  adjusted u p q r = (N.second ∙ q) , (N.third ∙ r) , N.vanishes p q
    where module N = ProbeRotationNormalization.On u

module On (v : W →∙ M) (t : Tame v) where
  private
    x = entry 3 ∘∙ v
    y = entry 4 ∘∙ v
    abstract
      low : SqRed⁺ 53 2 (D.class 52 W (fst x)) ≡ 0ₕ∙ 55
      low = cong (SqRed⁺ 53 2) (D.pointed 52 W x) ∙ fst t
      high : expression {W} (D.class 52 W (fst x)) (D.class 53 W (fst y)) ≡ 0ₕ∙ 60
      high = cong₂ (expression {W}) (D.pointed 52 W x) (D.pointed 53 W y)
        ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 60) refl) ∙ fst (snd t)
    module B = ProbeR43Calibrated.On (fst x) (fst y) low high using (mark)
    module V = Marks.Over.AtTest 58 M (compGroupHom (coHomHom∙ 59 v) character) using (silent)
  abstract
    canonical : R.Null (fst (operation ∘∙ v))
    canonical = B.mark (T.map (λ h x i → fst (h i) x) (Iso.fun ST.PathIdTrunc₀Iso
      (cong (coHomFun∙ 60 v) represents ∙ fst (snd t))))

    column : (z : M →∙ K 60) → ∣ z ∣₂ ≡ value → R.Null (fst (z ∘∙ v))
    column z e = R.connect (EMTrackTransport.On.Along.apply 58 W character v
        {a = fst z} {b = fst operation} (V.silent (snd (snd t))
          (T.map (λ h x i → fst (h i) x) (Iso.fun ST.PathIdTrunc₀Iso (e ∙ sym represents)))))
      canonical

    from : (z : M →∙ K 60) → ∣ z ∣₂ ≡ value →
      {a : typ W → E 60} → Track a (fst (z ∘∙ v)) → R.Null a
    from z e p = R.connect (R.fixed p) (column z e)
