{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FourteenthCriterion where

-- Two sufficient conditions for the marked chart. The first
-- concerns only stabilization from S⁵. The second isolates the
-- possible torsion of order three in the stable group.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Fin.Properties using (Iso-Fin×Fin-Fin·)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetQuotients as Q
open import Cubical.Homotopy.Group.Base using (π'; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using
  (IsGroupHom; isInjective; isSurjective; isInKer; GroupEquiv; bijIso)
open import Cubical.Algebra.Group.MorphismProperties using
  (compGroupHom; isInjective→isMono; BijectionIsoToGroupEquiv; compGroupEquiv; invGroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemThree.FiniteFamilyBound using (ImageBound; Bound; image-surjection)
open import StemThree.BoundExhaustion using (exhausts)
open import StemThree.TwoPrimaryReadout using (multiply)
open import EighthClassification using (Klein)
open import FourteenthDescent using (Stable)
open import FourteenthUpper using (from-five; residues-from-five; six-from-five)
open import KappaMark using (ExponentTwo; project; detects)
open import KappaConstruction using (Kappa)
open import KappaIndependence using (projection; residues; inclusion; injective; first; second)
import MarkedSigmaSquare as Square
import SigmaResidue
open IsGroupHom

Bottom = π' 19 (S₊∙ 5)
ZeroImage = (x : Bottom) → isInKer from-five x
NoThreeTorsion = (x : fst Stable) → pos 3 ℤ[ Stable ]· x ≡ 1π' 30 → x ≡ 1π' 30
EvenImage = (x : Bottom) → isInKer projection (fst from-five x)

private
  module A = GroupStr (snd Stable)
  code : Iso (fst Klein) (Fin 4)
  code = Iso-Fin×Fin-Fin· {2} {2}

  abstract
    onto : isSurjective projection
    onto = Q.[]surjective

    cover : Bound 4 (fst residues) → isSurjective inclusion
    cover small x = T.map (λ { (v , t) → Iso.inv code v , t })
      (exhausts small (λ i → fst inclusion (Iso.inv code i)) cancel x)
      where
      cancel : {i j : Fin 4} → fst inclusion (Iso.inv code i) ≡ fst inclusion (Iso.inv code j) → i ≡ j
      cancel {i} {j} p = sym (Iso.sec code i)
        ∙ cong (Iso.fun code) (isInjective→isMono inclusion injective {Iso.inv code i} {Iso.inv code j} p)
        ∙ Iso.sec code j

quotient : EvenImage → GroupEquiv Klein residues
quotient p = BijectionIsoToGroupEquiv (bijIso inclusion injective
  (cover (image-surjection project onto (residues-from-five 1
    (λ _ f → T.∣ (λ _ → (0 , tt)) , (λ i j _ → p (f i) ∙ sym (p (f j))) ∣₁)))))

six : ZeroImage → (x : fst Stable) → pos 6 ℤ[ Stable ]· x ≡ A.1g
six vanish x = T.rec (A.is-set _ _) (λ { (v , t) → sym t ∙ vanish v }) (six-from-five x)

exponent : ZeroImage → NoThreeTorsion → ExponentTwo
exponent vanish cancel x = cancel _ (sym (multiply Stable x 3 2) ∙ six vanish x)

module Complete (vanish : ZeroImage) (cancel : NoThreeTorsion) where
  private
    abstract
      mono : isInjective projection
      mono x q = T.rec (A.is-set _ _) (λ { (v , t) → sym t ∙ exponent vanish cancel v })
        (transport (SigmaResidue.divisible x) (sym q))

    eq = BijectionIsoToGroupEquiv (bijIso projection mono onto)
    p : EvenImage
    p x = cong project (vanish x) ∙ pres1 (snd projection)

  chart : GroupEquiv Klein Stable
  chart = compGroupEquiv (quotient p) (invGroupEquiv eq)

  abstract
    square : fst (fst chart) ((1 , tt) , (0 , tt)) ≡ Square.value
    square = cong (invEq (fst eq)) first ∙ retEq (fst eq) Square.value

    bracket : Kappa (fst (fst chart) ((0 , tt) , (1 , tt)))
    bracket = transport (sym (detects _)) (secEq (fst eq) _ ∙ second)
