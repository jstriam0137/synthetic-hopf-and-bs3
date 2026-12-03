{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.ProductCohomologyRange where

-- In the actual wedge-to-product connectivity range, reduced cohomology
-- of a product is the product of the two reduced cohomology groups.
-- The equivalence is the actual pair of coordinate restrictions.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Int using (pos)
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; makeIsGroupHom)
open import Cubical.HITs.Wedge.Base using (_⋁∙ₗ_; ⋁↪)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.BlakersMassey using (isConnected⋁↪)
open import Cubical.Homotopy.EilenbergSteenrod using (module coHomTheory)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Cohomology.EilenbergMacLane.Base
  using (coHomRedGr; coHomRed; coHomFun∙; coHomHom∙)
open import Cubical.Cohomology.EilenbergMacLane.EilenbergSteenrod
  using (satisfies-ES)
import HopfInvariantOne.Geometry.ConnectedCohomology as CH

private
  variable
    ℓ ℓ' : Level

Product∙ : (A B : Pointed ℓ) → Pointed ℓ
Product∙ A B = (typ A × typ B) , (pt A , pt B)

left-inclusion : (A B : Pointed ℓ) → A →∙ Product∙ A B
left-inclusion A B = (λ a → a , pt B) , refl

right-inclusion : (A B : Pointed ℓ) → B →∙ Product∙ A B
right-inclusion A B = (λ b → pt A , b) , refl

module Binary (G : AbGroup ℓ') (d : ℕ) (A B : Pointed ℓ)
  (n m : ℕ)
  (connected-A : isConnected (2 + n) (typ A))
  (connected-B : isConnected (2 + m) (typ B))
  (bound : 2 + d ≤ suc m + suc n) where

  private
    wedge-inclusion : (A ⋁∙ₗ B) →∙ Product∙ A B
    wedge-inclusion = ⋁↪ , refl

    connected-wedge : isConnectedFun (2 + d) (wedge-inclusion .fst)
    connected-wedge = isConnectedFun≤ (2 + d) (suc m + suc n) (wedge-inclusion .fst) bound
      (isConnected⋁↪ connected-A connected-B)

    module W = CH.Pullback G d wedge-inclusion connected-wedge

    composite : AbGroupEquiv (coHomRedGr d G (Product∙ A B))
      (dirProdAb (coHomRedGr d G A) (coHomRedGr d G B))
    composite = compGroupEquiv W.cohomology-equivalence
      (coHomTheory.BinaryWedge (satisfies-ES G) (pos d))

  restriction : coHomRed d G (Product∙ A B) → coHomRed d G A × coHomRed d G B
  restriction x = coHomFun∙ d (left-inclusion A B) x , coHomFun∙ d (right-inclusion A B) x

  restriction-is-composite : composite .fst .fst ≡ restriction
  restriction-is-composite = funExt (ST.elim (λ _ → isOfHLevelPath 2 (isSet× ST.squash₂ ST.squash₂) _ _)
    (λ h → ΣPathP
      (cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM d) refl) ,
       cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM d) refl))))

  equivalence : AbGroupEquiv (coHomRedGr d G (Product∙ A B))
    (dirProdAb (coHomRedGr d G A) (coHomRedGr d G B))
  equivalence .fst = restriction , subst isEquiv restriction-is-composite (composite .fst .snd)
  equivalence .snd = makeIsGroupHom (λ x y → ΣPathP
    (IsGroupHom.pres· (coHomHom∙ d (left-inclusion A B) .snd) x y ,
     IsGroupHom.pres· (coHomHom∙ d (right-inclusion A B) .snd) x y))

  equivalence-is-restriction : equivalence .fst .fst ≡ restriction
  equivalence-is-restriction = refl
