{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.EMBottomProductAxes where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (isoFunInjective)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Foundations.HLevels using (isProp→isSet)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (suc-≤-suc; ≤SumRight)
open import Cubical.Data.Int using (pos)
open import Cubical.Data.Sigma using (_×_; ΣPathP)
open import Cubical.HITs.Wedge.Base using (_⋁∙ₗ_; ⋁↪)
open import Cubical.Homotopy.BlakersMassey using (isConnected⋁↪)
open import Cubical.Homotopy.Connected using (isConnectedFun; isConnectedFun≤)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM; isHomogeneousEM)
open import Cubical.Homotopy.EilenbergSteenrod using (module coHomTheory)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomFun; coHomFun∙; coHom≅coHomRed)
open import Cubical.Cohomology.EilenbergMacLane.EilenbergSteenrod using (satisfies-ES)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.ConnectedCohomologyInjective as Range
open import HopfInvariantOne.Geometry.ProductCohomologyRange using (Product∙; left-inclusion; right-inclusion)

module At (G : AbGroup ℓ-zero) (n : ℕ) where
  d = suc n
  K = EM∙ G d
  K² = Product∙ K K
  H = coHom d G (typ K²)
  left = left-inclusion K K
  right = right-inclusion K K
  private
    wedge : (K ⋁∙ₗ K) →∙ K²
    wedge = ⋁↪ , refl
    connected : isConnectedFun (suc d) (wedge .fst)
    connected = isConnectedFun≤ (suc d) (d + d) (wedge .fst) (suc-≤-suc ≤SumRight)
      (isConnected⋁↪ {A = K} {B = K} (isConnectedEM {G' = G} d) (isConnectedEM {G' = G} d))
    liftK = coHom≅coHomRed n G K .fst .fst
    liftK² = coHom≅coHomRed n G K² .fst
    read = coHomTheory.BinaryWedge (satisfies-ES G) (pos d) {A = K} {B = K} .fst
    pair : H → _
    pair x = read .fst (coHomFun∙ d wedge (liftK² .fst x))
    l : (x : H) → pair x .fst ≡ liftK (coHomFun d (left .fst) x)
    l = ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _)) λ f →
      cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM d) refl)
    r : (x : H) → pair x .snd ≡ liftK (coHomFun d (right .fst) x)
    r = ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _)) λ f →
      cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM d) refl)

  abstract
    detect : (x y : H) → coHomFun d (left .fst) x ≡ coHomFun d (left .fst) y
      → coHomFun d (right .fst) x ≡ coHomFun d (right .fst) y → x ≡ y
    detect x y xl xr = isoFunInjective (equivToIso liftK²) x y
      (Range.At.faithful G d wedge connected (liftK² .fst x) (liftK² .fst y)
        (isoFunInjective (equivToIso read) _ _ (ΣPathP
          (l x ∙ cong liftK xl ∙ sym (l y) , r x ∙ cong liftK xr ∙ sym (r y)))))
