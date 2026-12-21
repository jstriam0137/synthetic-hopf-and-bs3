{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CircleSixteen where

-- The next integral class on the circle bundle over ΩS³ has order
-- eight. This gives the incidence needed for the β₁ test.
open import Cubical.Foundations.Equiv using (equivToIso)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (isSetℕ)
open import Cubical.ZCohomology.RingStructure.GradedCommutativity using (gradedComm-⌣)
open import StemSeven.JamesPowers using (W)
import StemSeven.WordDerivative as D
open import SeventhDividedPower using (septic)
open import JamesMixedFourteen using (D₇)
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; module PlusBis)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import Cubical.HITs.SetTruncation as ST
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.RingStructure.CupProduct
open import StemSeven.ProjectiveExtension using (L)
open import StemSeven.JamesPowers using (mul)
open import StemSeven.WordCoordinates hiding (eighth)
open PlusBis
open import CircleWordOrder using (module Step; thirteen; fourteen)
open import EighthDividedPower using (octic; eighth)

private
  pull : (n : ℕ) → GroupIso (coHomGr n W) (coHomGr n L)
  pull n = coHomIso n (equivToIso encode)

  shift : (n : ℕ) → GroupIso (coHomGr (2 +' n) L) (coHomGr n L)
  shift n = compGroupIso (invGroupIso (pull (2 +' n)))
    (compGroupIso (D.On.shift n) (pull n))

  from-word : (n : ℕ) (f : W → coHomK n) → coHom n L
  from-word n f = coHomFun n (fst encode) ST.∣ f ∣₂

  next : (n : ℕ) (f : W → coHomK (2 +' n)) (d : W → coHomK n) → D.On.Law n f d →
    Integral n (from-word n d) → Integral (2 +' n) (from-word (2 +' n) f)
  next n f d law (e , p) = compGroupIso (shift n) e ,
    (cong (Iso.fun (fst e)) (cong (Iso.fun (fst (pull n)))
      (cong (Iso.fun (fst (D.On.shift n))) (Iso.ret (fst (pull (2 +' n))) ST.∣ f ∣₂)
        ∙ D.On.compute n f d law)) ∙ p)

  raise-zero : (n : ℕ) → ((x : coHom n L) → x ≡ 0ₕ n) →
    (x : coHom (2 +' n) L) → x ≡ 0ₕ (2 +' n)
  raise-zero n low x = sym (Iso.ret (fst (shift n)) x)
    ∙ cong (Iso.inv (fst (shift n))) (low _) ∙ IsGroupHom.pres1 (snd (invGroupIso (shift n)))

D₈ : coHom 16 L
D₈ = from-word 16 octic

abstract
  fifteen : (x : coHom 15 L) → x ≡ 0ₕ 15
  fifteen = raise-zero 13 thirteen

  sixteen : Integral 16 D₈
  sixteen = next 14 octic septic (λ _ _ → refl) fourteen

  eight : D₇ ⌣ D₁ ≡ mul 8 D₈
  eight = gradedComm-⌣ 14 2 D₇ D₁
    ∙ cong (λ p → subst (λ n → coHom n L) p (D₁ ⌣ D₇))
      (isSetℕ _ _ (+'-comm 2 14) refl)
    ∙ transportRefl _ ∙ eighth (fst encode)

module Sixteen = Step 14 6 D₇ D₈ fifteen fourteen sixteen eight
