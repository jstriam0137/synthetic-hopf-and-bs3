{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SeventhCoordinate where

-- Compare the degree-two class of the tautological circle bundle
-- with the suspension unit on the bottom line. The choice of chart
-- can affect only its sign.
open import Cubical.Foundations.Prelude
import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv; isoFunInjective)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.ZAction using (groupEquivPresGen)
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.HITs.Sn using (S₊; sphereConnected)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import TorusSmallRestriction using (BT)
open import StemSeven.ProjectiveExtension using (module CP; line; basis; total)
open import StemSeven.FifthRead using (read; bottom-unit)
import StemSeven.CircleFifth as U
import StemThree.MixedCoverSphereDegree as Sphere

import StemSeven.ProjectiveCoordinate as Five

incl7 : CP.HP 1 → CP.HP 7
incl7 z = CP.inclusion 6 (CP.inclusion 5 (Five.incl5 z))

t : coHom 2 (CP.HP 7)
t = coHomFun 2 (CP.classifier 7) U.c

private
  conn : (n k : ℕ) → isConnected k (CP.Total n) → isConnectedFun k (CP.classifier n)
  conn n k h b = Tr.rec isPropIsContr (λ p → subst (λ u → isConnected k (fiber (CP.classifier n) u)) p
    (isConnectedRetractFromIso k (Isoᵗ n) h))
    (fst (isConnectedPath 1 (isConnectedSubtr 2 1 (isConnectedEM {G' = ℤAbGroup} 2)) (pt BT) b))
    where
    Isoᵗ : (m : ℕ) → Iso (fiber (CP.classifier m) (pt BT)) (CP.Total m)
    Iso.fun (Isoᵗ m) (v , r) = v , sym r
    Iso.inv (Isoᵗ m) (v , r) = v , sym r
    Iso.sec (Isoᵗ m) _ = refl
    Iso.ret (Isoᵗ m) _ = refl

  abstract
    low : isConnectedFun 4 (CP.classifier 1)
    low = conn 1 4 (isConnectedRetractFromIso 4 (equivToIso (total 1)) (sphereConnected 3))

    high : isConnectedFun 16 (CP.classifier 7)
    high = conn 7 16 (isConnectedRetractFromIso 16 (equivToIso (total 7)) (sphereConnected 15))

  pull : (n k : ℕ) → Cubical.Foundations.HLevels.isOfHLevel (2 Cubical.Data.Nat.+ k) (coHomK k) → isConnectedFun (2 Cubical.Data.Nat.+ k) (CP.classifier n) →
    GroupEquiv (coHomGr k (typ BT)) (coHomGr k (CP.HP n))
  fst (pull n k level c) = isoToEquiv (ST.setTruncIso (elim.isIsoPrecompose (CP.classifier n)
    (2 Cubical.Data.Nat.+ k) (λ _ → coHomK k , level) c))
  snd (pull n k level c) = snd (coHomMorph k (CP.classifier n))

  p₁ = pull 1 2 (Tr.isOfHLevelTrunc 4) low
  p₇ = pull 7 2 (Tr.isOfHLevelTrunc 4) (isConnectedFunSubtr 4 12 _ high)

  abstract
    commute : (x : coHom 2 (typ BT)) →
      coHomFun 2 incl7 (coHomFun 2 (CP.classifier 7) x) ≡ coHomFun 2 (CP.classifier 1) x
    commute = ST.elim (λ _ → ST.isSetPathImplicit) (λ _ → refl)

pull14 : GroupEquiv (coHomGr 14 (typ BT)) (coHomGr 14 (CP.HP 7))
pull14 = pull 7 14 (Tr.isOfHLevelTrunc 16) high

abstract
  sign : (coHomFun 2 incl7 t ≡ read basis)
    ⊎ (coHomFun 2 incl7 t ≡ GroupStr.inv (snd (coHomGr 2 (CP.HP 1))) (read basis))
  sign = subst (λ x → (x ≡ read basis) ⊎
    (x ≡ GroupStr.inv (snd (coHomGr 2 (CP.HP 1))) (read basis)))
    (commute5 U.c ∙ sym (commute U.c)) Five.sign
    where
    commute5 : (x : coHom 2 (typ BT)) →
      coHomFun 2 Five.incl5 (coHomFun 2 (CP.classifier 5) x) ≡ coHomFun 2 (CP.classifier 1) x
    commute5 = ST.elim (λ _ → ST.isSetPathImplicit) (λ _ → refl)

  injective : (x y : coHom 2 (CP.HP 7)) → coHomFun 2 incl7 x ≡ coHomFun 2 incl7 y → x ≡ y
  injective x y same = sym (secEq (fst p₇) x) ∙ cong (fst (fst p₇))
    (isoFunInjective (equivToIso (fst p₁)) _ _ (sym (path x) ∙ same ∙ path y)) ∙ secEq (fst p₇) y
    where
    path : (z : coHom 2 (CP.HP 7)) → coHomFun 2 incl7 z ≡ fst (fst p₁) (invEq (fst p₇) z)
    path z = cong (coHomFun 2 incl7) (sym (secEq (fst p₇) z)) ∙ commute (invEq (fst p₇) z)
