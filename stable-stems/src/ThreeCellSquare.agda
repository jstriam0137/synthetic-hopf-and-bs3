{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThreeCellSquare where

-- A null composite S¹⁴ → S¹¹ → S⁸ would extend the second map over
-- the cone on the first. Its cofiber would have cells in degrees 8, 12, 16.
-- Detect Sq⁴ twice, first by restriction, then by the connecting homomorphism.
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Nat.Order using (_≤_; <→≢)
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Pushout.Base using (inr)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; coHomHom∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow; cofiber-extension∙; cofiber-map∙)
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
import HopfInvariantOne.Geometry.SphereInitialEMStage as Sphere
import HopfInvariantOne.Geometry.SphereConeRestriction as Restrict
import HopfInvariantOne.Geometry.InitialCoordinateParity as Parity
open import HopfInvariantOne.Geometry.SuspendedSqWitness using (Witness)
import HopfInvariantOne.Geometry.DetectedSquareOnBottom as Detect
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural; module Connecting)

private
  H : ℕ → Pointed₀ → Type₀
  H n A = coHomRed n ℤ/2 A

  -- A gap on both sides of the cofiber term forces vanishing there.
  gap : {A B : Pointed₀} (f : A →∙ B) (d : ℕ)
    → ((x : H d A) → x ≡ 0ₕ∙ d)
    → ((x : H (suc d) B) → x ≡ 0ₕ∙ (suc d))
    → (x : H (suc d) (PointedArrow.Cofiber f)) → x ≡ 0ₕ∙ (suc d)
  gap f d left right x = PT.rec (ST.squash₂ _ _)
    (λ { (y , p) → sym p ∙ cong (L.connecting .fst) (left y) ∙ IsGroupHom.pres1 (L.connecting .snd) })
    (L.kernel-quotient-image-connecting x (right _))
    where module L = LES.Sequence f ℤ/2 d

  on-eight = Sphere.Initial.other-degree 7
  on-eleven = Sphere.Initial.other-degree 10
  on-fourteen = Sphere.Initial.other-degree 13

Sq44 : Type₁
Sq44 = {X : Pointed₀} (x : H 8 X) → SqRed⁺ 8 1 x ≡ 0ₕ∙ 9 → SqRed⁺ 8 2 x ≡ 0ₕ∙ 10
  → SqRed⁺ 12 4 (SqRed⁺ 8 4 x) ≡ 0ₕ∙ 16

module Test (f : S₊∙ 11 →∙ S₊∙ 8) (g : S₊∙ 14 →∙ S₊∙ 11)
  {i : 4 ≤ 8} {j : 4 ≤ 11}
  (first : Witness (PointedArrow.Cofiber f) 8 4 i)
  (second : Witness (PointedArrow.Cofiber g) 11 4 j) where
  private
    module F = PointedArrow f
    module G = PointedArrow g
    module D₈ = Detect.At 6 10 4 (3 , refl) i f
    module D₁₁ = Detect.At 9 13 4 (3 , refl) j g
    module P = Parity.Sphere 6
    base : H 8 (S₊∙ 8)
    base = ST.∣ P.I.fundamental ∣₂

    vanish₈ : (x : H 8 G.Cofiber) → x ≡ 0ₕ∙ 8
    vanish₈ = gap g 7 (on-fourteen 6 (<→≢ (6 , refl))) (on-eleven 7 (<→≢ (2 , refl)))

    vanish₉ : (x : H 9 G.Cofiber) → x ≡ 0ₕ∙ 9
    vanish₉ = gap g 8 (on-fourteen 7 (<→≢ (5 , refl))) (on-eleven 8 (<→≢ (1 , refl)))

  module Extension (null : (a : typ (S₊∙ 14)) → f .fst (g .fst a) ≡ pt (S₊∙ 8)) where
    private
      d : G.Cofiber →∙ S₊∙ 8
      d = cofiber-extension∙ (g .fst) (pt (S₊∙ 8)) (f .fst) (λ a → sym (null a))
      module D = PointedArrow d
      module L = LES.Sequence d ℤ/2 11
      module U = LES.Sequence d ℤ/2 15

      lower : F.Cofiber →∙ D.Cofiber
      lower = cofiber-map∙ (f .fst) (d .fst) inr (λ x → x) (λ _ → refl)

      restrict : (x : H 8 D.Cofiber) → coHomFun∙ 8 F.quotient (coHomFun∙ 8 lower x)
        ≡ coHomFun∙ 8 D.quotient x
      restrict x = Exact.Functor.compose ℤ/2 8 F.quotient lower x
        ∙ Exact.Functor.homotopy ℤ/2 8 (lower ∘∙ F.quotient) D.quotient (λ _ → refl) x

      gap₉ : (x : H 9 D.Cofiber) → x ≡ 0ₕ∙ 9
      gap₉ = gap d 8 vanish₈ (on-eight 8 (λ p → <→≢ (0 , refl) (sym p)))

      gap₁₀ : (x : H 10 D.Cofiber) → x ≡ 0ₕ∙ 10
      gap₁₀ = gap d 9 vanish₉ (on-eight 9 (λ p → <→≢ (1 , refl) (sym p)))

      square-middle : (x : H 8 D.Cofiber) → coHomFun∙ 8 D.quotient x ≡ base
        → ¬ (SqRed⁺ 8 4 x ≡ 0ₕ∙ 12)
      square-middle x hx zero = D₈.detects first (coHomFun∙ 8 lower x)
        (λ q → P.fundamental-nonzero (sym hx ∙ sym (restrict x) ∙ q))
        (sym (SqRed⁺-natural 8 4 lower x) ∙ cong (coHomFun∙ 12 lower) zero
          ∙ IsGroupHom.pres1 (coHomHom∙ 12 lower .snd))

      square-upper : (y : H 11 G.Cofiber) → ¬ (y ≡ 0ₕ∙ 11)
        → ¬ (SqRed⁺ 12 4 (L.connecting .fst y) ≡ 0ₕ∙ 16)
      square-upper y nz zero = D₁₁.detects second y
        (λ p → nz (Restrict.At.kernel-zero 9 13 (<→≢ (3 , refl)) g y p))
        (U.connecting-injective-if-restriction-zero
          (λ x → cong (coHomFun∙ 15 d) (on-eight 14 (λ p → <→≢ (6 , refl) (sym p)) x)
            ∙ IsGroupHom.pres1 (coHomHom∙ 15 d .snd))
          (SqRed⁺ 11 4 y) (sym (Connecting.Sq-connecting d 11 4 y) ∙ zero))

      obstruction : Sq44 → (x : H 8 D.Cofiber) → coHomFun∙ 8 D.quotient x ≡ base → ⊥
      obstruction adem x hx = PT.rec isProp⊥
        (λ { (y , p) → square-upper y
          (λ q → square-middle x hx (sym p ∙ cong (L.connecting .fst) q ∙ IsGroupHom.pres1 (L.connecting .snd)))
          (cong (SqRed⁺ 12 4) p ∙ adem x (gap₉ _) (gap₁₀ _)) })
        (L.kernel-quotient-image-connecting (SqRed⁺ 8 4 x)
          (on-eight 11 (λ p → <→≢ (3 , refl) (sym p)) _))

    impossible : Sq44 → ⊥
    impossible adem = PT.rec isProp⊥ (λ { (x , hx) → obstruction adem x hx })
      (Exact.Exact.kernel-to-image d ℤ/2 8 base (vanish₈ _))
