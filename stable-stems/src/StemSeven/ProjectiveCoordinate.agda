{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.ProjectiveCoordinate where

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

incl5 : CP.HP 1 → CP.HP 5
incl5 z = CP.inclusion 4 (CP.inclusion 3 (CP.inclusion 2 (CP.inclusion 1 z)))

t : coHom 2 (CP.HP 5)
t = coHomFun 2 (CP.classifier 5) U.c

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

    high : isConnectedFun 12 (CP.classifier 5)
    high = conn 5 12 (isConnectedRetractFromIso 12 (equivToIso (total 5)) (sphereConnected 11))

  pull : (n k : ℕ) → Cubical.Foundations.HLevels.isOfHLevel (2 Cubical.Data.Nat.+ k) (coHomK k) → isConnectedFun (2 Cubical.Data.Nat.+ k) (CP.classifier n) →
    GroupEquiv (coHomGr k (typ BT)) (coHomGr k (CP.HP n))
  fst (pull n k level c) = isoToEquiv (ST.setTruncIso (elim.isIsoPrecompose (CP.classifier n)
    (2 Cubical.Data.Nat.+ k) (λ _ → coHomK k , level) c))
  snd (pull n k level c) = snd (coHomMorph k (CP.classifier n))

  p₁ = pull 1 2 (Tr.isOfHLevelTrunc 4) low
  p₅ = pull 5 2 (Tr.isOfHLevelTrunc 4) (isConnectedFunSubtr 4 8 _ high)

  abstract
    commute : (x : coHom 2 (typ BT)) →
      coHomFun 2 incl5 (coHomFun 2 (CP.classifier 5) x) ≡ coHomFun 2 (CP.classifier 1) x
    commute = ST.elim (λ _ → ST.isSetPathImplicit) (λ _ → refl)

  H = coHomGr 2 (CP.HP 1)
  unit = read basis
  generator : coHom 2 (S₊ 2)
  generator = ST.∣ Tr.∣_∣ₕ ∣₂

  chart : GroupEquiv (coHomGr 2 (S₊ 2)) H
  chart = GroupIso→GroupEquiv (coHomIso 2 (equivToIso line))

  d : GroupEquiv H ℤGroup
  d = compGroupEquiv (invGroupEquiv chart) (GroupIso→GroupEquiv (Sphere.degree 1))

  abstract
    calibrate : fst (fst d) unit ≡ pos 1
    calibrate = cong (Iso.fun (fst (Sphere.degree 1)))
      (cong (invEq (fst chart)) eq ∙ retEq (fst chart) generator)
      ∙ Sphere.generator-unit 1
      where
      eq : unit ≡ fst (fst chart) generator
      eq = cong ST.∣_∣₂ (funExt λ x → bottom-unit (fst line x))

    signed : (fst (fst p₁) U.c ≡ unit) ⊎ (fst (fst p₁) U.c ≡ GroupStr.inv (snd H) unit)
    signed = compare (groupEquivPresGen _ U.coordinate U.c (inl U.unit) (compGroupEquiv p₁ d))
      where
      compare : (fst (fst d) (fst (fst p₁) U.c) ≡ pos 1)
        ⊎ (fst (fst d) (fst (fst p₁) U.c) ≡ GroupStr.inv (snd ℤGroup) (pos 1))
        → (fst (fst p₁) U.c ≡ unit) ⊎ (fst (fst p₁) U.c ≡ GroupStr.inv (snd H) unit)
      compare (inl p) = inl (isoFunInjective (equivToIso (fst d)) _ _ (p ∙ sym calibrate))
      compare (inr p) = inr (isoFunInjective (equivToIso (fst d)) _ _
        (p ∙ sym (IsGroupHom.presinv (snd d) unit ∙ cong (GroupStr.inv (snd ℤGroup)) calibrate)))

pull10 : GroupEquiv (coHomGr 10 (typ BT)) (coHomGr 10 (CP.HP 5))
pull10 = pull 5 10 (Tr.isOfHLevelTrunc 12) high

abstract
  sign : (coHomFun 2 incl5 t ≡ read basis)
    ⊎ (coHomFun 2 incl5 t ≡ GroupStr.inv (snd (coHomGr 2 (CP.HP 1))) (read basis))
  sign = subst (λ x → (x ≡ unit) ⊎ (x ≡ GroupStr.inv (snd H) unit)) (sym (commute U.c)) signed

  injective : (x y : coHom 2 (CP.HP 5)) → coHomFun 2 incl5 x ≡ coHomFun 2 incl5 y → x ≡ y
  injective x y same = sym (secEq (fst p₅) x) ∙ cong (fst (fst p₅))
    (isoFunInjective (equivToIso (fst p₁)) _ _ (sym (path x) ∙ same ∙ path y)) ∙ secEq (fst p₅) y
    where
    path : (z : coHom 2 (CP.HP 5)) → coHomFun 2 incl5 z ≡ fst (fst p₁) (invEq (fst p₅) z)
    path z = cong (coHomFun 2 incl5) (sym (secEq (fst p₅) z)) ∙ commute (invEq (fst p₅) z)
