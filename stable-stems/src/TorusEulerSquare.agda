{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module TorusEulerSquare where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Univalence using (ua)
open import Cubical.Data.Nat.Base using (ℕ; suc; predℕ)
open import Cubical.Data.Nat.Properties using (snotz; isSetℕ; module PlusBis)
open PlusBis using (_+'_; +'-assoc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Algebra.Group.Base using (Group; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Exact using (SES→isEquiv)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Instances.Unit using (GroupIsoUnitGroup→isContr; isContr→≡UnitGroup)
open import Cubical.Algebra.Group.ZAction using (groupEquivPresGen)
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.HITs.Sn.Base using (S₊; ptSn)
open import Cubical.HITs.Susp using (congSuspIso)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.HITs.Truncation using (setTruncTrunc2Iso; propTruncTrunc1Iso)
open import Cubical.Homotopy.Connected using (isConnectedPath; isConnectedSubtr)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM; Iso-EM-ΩEM+1)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.Groups.Connected using (H⁰-connected)
open import Cubical.ZCohomology.Groups.Unit using (Hⁿ-contrType≅0)
open import Cubical.ZCohomology.Groups.Sn using (Hⁿ-Sᵐ≅0)
open import Cubical.ZCohomology.Gysin using (module Gysin)
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣_)
open import Cubical.ZCohomology.RingStructure.RingLaws using (1⌣; rUnit⌣; assoc-⌣)
import SyntheticGeometry.BS3.TorusSource as Source
import TorusSmallRestriction as Small
open Small using (BT)

private
  paths : (x y : typ BT) → ST.∥ x ≡ y ∥₂
  paths x y = Iso.inv setTruncTrunc2Iso (fst (isConnectedPath 2 (isConnectedEM {G' = ℤAbGroup} 2) x y))

  h0 = GroupIso→GroupEquiv (H⁰-connected (pt BT) (λ x →
    ST.rec (isProp→isSet PT.squash₁) PT.∣_∣₁ (paths (pt BT) x)))

module Bundle (P : typ BT → Type₀) (n : ℕ) (chart : Iso (P (pt BT)) (S₊ (suc n))) where
  module G = Gysin BT P paths (suc (suc n)) (congSuspIso chart) refl

  restriction : (k : ℕ) → isContr (coHom k G.E') → isContr (coHom (suc k) G.E')
    → isEquiv (fst (G.cofibSeq.j* (suc k)))
  restriction k v v' = SES→isEquiv
    {L = coHomGr k G.E'} {R = coHomGr (suc k) G.E'} {H = coHomGr (suc k) (typ BT)}
    (isContr→≡UnitGroup {G = coHomGr k G.E'} v)
    (isContr→≡UnitGroup {G = coHomGr (suc k) G.E'} v')
    (G.E-susp k) (G.cofibSeq.j* (suc k)) (G.p-hom (suc k))
    (G.Ker-j⊂Im-Susp k) (G.cofibSeq.Ker-p⊂Im-j (suc k))

  cup : (i : ℕ) → isEquiv (fst (G.cofibSeq.j* (i +' suc (suc n))))
    → GroupEquiv (coHomGr i (typ BT)) (coHomGr (i +' suc (suc n)) (typ BT))
  fst (fst (cup i v)) = fst (G.⌣-hom i)
  snd (fst (cup i v)) = subst (λ m → isEquiv (fst m)) (G.ϕ∘j≡ i)
    (snd (compEquiv (fst (G.ϕ i)) (fst (G.cofibSeq.j* _) , v)))
  snd (cup i v) = snd (G.⌣-hom i)

private
  circle-bundle = λ (u : typ BT) → pt BT ≡ u
  module C = Bundle circle-bundle 0
    (compIso (invIso (Iso-EM-ΩEM+1 1)) (equivToIso (Source.Circle.equivalence .fst)))
  vanish-circle : (k : ℕ) → isContr (coHom (suc k) C.G.E')
  vanish-circle k = GroupIsoUnitGroup→isContr
    (invGroupIso (Hⁿ-contrType≅0 k (isContrSingl (pt BT))))
abstract
  c : coHom 2 (typ BT)
  c = C.G.e

  circle-square : GroupEquiv (coHomGr 0 (typ BT)) (coHomGr 4 (typ BT))
  circle-square = compGroupEquiv
    (C.cup 0 (C.restriction 1 (vanish-circle 0) (vanish-circle 1)))
    (C.cup 2 (C.restriction 3 (vanish-circle 2) (vanish-circle 3)))

  circle-square-at-one : circle-square .fst .fst 1⌣ ≡ c ⌣ c
  circle-square-at-one = cong (_⌣ c) (rUnit⌣ 2 c)

  cup-four : GroupEquiv (coHomGr 4 (typ BT)) (coHomGr 6 (typ BT))
  cup-four = C.cup 4 (C.restriction 5 (vanish-circle 4) (vanish-circle 5))

  cup-four-read : (v : coHom 4 (typ BT)) → cup-four .fst .fst v ≡ v ⌣ c
  cup-four-read v = refl

square-coordinate : GroupEquiv (coHomGr 4 (typ BT)) ℤGroup
square-coordinate = compGroupEquiv (invGroupEquiv circle-square) h0

square-at-one : square-coordinate .fst .fst (c ⌣ c) ≡ pos 1
square-at-one = cong (h0 .fst .fst) (cong (invEq (circle-square .fst))
  (sym circle-square-at-one) ∙ retEq (circle-square .fst) 1⌣)

cube-coordinate : GroupEquiv (coHomGr 6 (typ BT)) ℤGroup
cube-coordinate = compGroupEquiv (invGroupEquiv cup-four) square-coordinate

cube-at-one : cube-coordinate .fst .fst (c ⌣ (c ⌣ c)) ≡ pos 1
cube-at-one = cong (square-coordinate .fst .fst)
  (cong (invEq (cup-four .fst)) (assoc-⌣ 2 2 2 c c c
    ∙ cong (λ p → subst (λ n → coHom n (typ BT)) p ((c ⌣ c) ⌣ c))
      (isSetℕ _ _ (sym (+'-assoc 2 2 2)) refl)
    ∙ substRefl {B = λ n → coHom n (typ BT)} ((c ⌣ c) ⌣ c)
    ∙ sym (cup-four-read (c ⌣ c))) ∙ retEq (cup-four .fst) (c ⌣ c))
  ∙ square-at-one

private
  read-sign : {ℓ : Level} (G : Group ℓ) (k : GroupEquiv G ℤGroup)
    (x y : fst G) → k .fst .fst y ≡ pos 1
    → (k .fst .fst x ≡ pos 1) ⊎ (k .fst .fst x ≡ GroupStr.inv (snd ℤGroup) (pos 1))
    → (x ≡ y) ⊎ (x ≡ GroupStr.inv (snd G) y)
  read-sign G k x y q (inl p) = inl (isoFunInjective (equivToIso (k .fst)) _ _ (p ∙ sym q))
  read-sign G k x y q (inr p) = inr (isoFunInjective (equivToIso (k .fst)) _ _
    (p ∙ sym (IsGroupHom.presinv (k .snd) y ∙ cong (GroupStr.inv (snd ℤGroup)) q)))

module Quaternionic (chart : Small.bundle (pt BT) ≃ S₊ 3) where
  private
    module H = Bundle Small.bundle 2 (equivToIso chart)
    vanish : (m : ℕ) → (m ≡ 1 → ⊥) → isContr (coHom (suc m) H.G.E')
    vanish m neq = subst (λ E → isContr (coHom (suc m) E)) (sym (ua Small.total-sphere))
      (GroupIsoUnitGroup→isContr (invGroupIso (Hⁿ-Sᵐ≅0 m 1 neq)))

  abstract
    e : coHom 4 (typ BT)
    e = H.G.e

    cup-e : GroupEquiv (coHomGr 0 (typ BT)) (coHomGr 4 (typ BT))
    cup-e = H.cup 0 (H.restriction 3 (vanish 2 (λ p → snotz (cong predℕ p)))
      (vanish 3 (λ p → snotz (cong predℕ p))))

    cup-e-at-one : cup-e .fst .fst 1⌣ ≡ e
    cup-e-at-one = rUnit⌣ 4 e

  private
    coord = compGroupEquiv (invGroupEquiv cup-e) h0
    at-one : coord .fst .fst e ≡ pos 1
    at-one = cong (h0 .fst .fst) (cong (invEq (cup-e .fst)) (sym cup-e-at-one)
      ∙ retEq (cup-e .fst) 1⌣)

  signed : (square-coordinate .fst .fst e ≡ pos 1)
    ⊎ (square-coordinate .fst .fst e ≡ GroupStr.inv (snd ℤGroup) (pos 1))
  signed = groupEquivPresGen _ coord e (inl at-one) square-coordinate

  euler-square : (e ≡ c ⌣ c) ⊎ (e ≡ GroupStr.inv (snd (coHomGr 4 (typ BT))) (c ⌣ c))
  euler-square = read-sign (coHomGr 4 (typ BT)) square-coordinate e (c ⌣ c) square-at-one signed
