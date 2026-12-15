{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module HigherStems.ThreeCellSquare where

-- A null composite S³⁰ → S²³ → S¹⁶ would produce a cofiber with
-- cells in degrees 16, 24 and 32. Two Sq⁸ witnesses contradict the
-- Adem relation, because Sq¹, Sq² and Sq⁴ vanish in the gaps.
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
open import HopfInvariantOne.Geometry.CofiberCounit using
  (module PointedArrow; cofiber-extension∙; cofiber-map∙)
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
import HopfInvariantOne.Geometry.SphereInitialEMStage as Sphere
import HopfInvariantOne.Geometry.SphereConeRestriction as Restrict
import HopfInvariantOne.Geometry.InitialCoordinateParity as Parity
open import HopfInvariantOne.Geometry.SuspendedSqWitness using (Witness)
import HopfInvariantOne.Geometry.DetectedSquareOnBottom as Detect
open import HopfInvariantOne.Geometry.SteenrodConnecting using
  (SqRed⁺; SqRed⁺-natural; module Connecting)

private
  H : ℕ → Pointed₀ → Type₀
  H n A = coHomRed n ℤ/2 A

  gap : {A B : Pointed₀} (f : A →∙ B) (d : ℕ)
    → ((x : H d A) → x ≡ 0ₕ∙ d)
    → ((x : H (suc d) B) → x ≡ 0ₕ∙ (suc d))
    → (x : H (suc d) (PointedArrow.Cofiber f)) → x ≡ 0ₕ∙ (suc d)
  gap f d left right x = PT.rec (ST.squash₂ _ _)
    (λ { (y , p) → sym p ∙ cong (L.connecting .fst) (left y)
      ∙ IsGroupHom.pres1 (L.connecting .snd) })
    (L.kernel-quotient-image-connecting x (right _))
    where module L = LES.Sequence f ℤ/2 d

  on-sixteen = Sphere.Initial.other-degree 15
  on-twenty-three = Sphere.Initial.other-degree 22
  on-thirty = Sphere.Initial.other-degree 29

Sq88 : Type₁
Sq88 = {X : Pointed₀} (x : H 16 X)
  → SqRed⁺ 16 1 x ≡ 0ₕ∙ 17
  → SqRed⁺ 16 2 x ≡ 0ₕ∙ 18
  → SqRed⁺ 16 4 x ≡ 0ₕ∙ 20
  → SqRed⁺ 24 8 (SqRed⁺ 16 8 x) ≡ 0ₕ∙ 32

module Test (f : S₊∙ 23 →∙ S₊∙ 16) (g : S₊∙ 30 →∙ S₊∙ 23)
  {i : 8 ≤ 16} {j : 8 ≤ 23}
  (first : Witness (PointedArrow.Cofiber f) 16 8 i)
  (second : Witness (PointedArrow.Cofiber g) 23 8 j) where

  private
    module F = PointedArrow f
    module G = PointedArrow g
    module D₁₆ = Detect.At 14 22 8 (7 , refl) i f
    module D₂₃ = Detect.At 21 29 8 (7 , refl) j g
    module P = Parity.Sphere 14
    base : H 16 (S₊∙ 16)
    base = ST.∣ P.I.fundamental ∣₂

    vanish₁₆ : (x : H 16 G.Cofiber) → x ≡ 0ₕ∙ 16
    vanish₁₆ = gap g 15 (on-thirty 14 (<→≢ (14 , refl)))
      (on-twenty-three 15 (<→≢ (6 , refl)))

    vanish₁₇ : (x : H 17 G.Cofiber) → x ≡ 0ₕ∙ 17
    vanish₁₇ = gap g 16 (on-thirty 15 (<→≢ (13 , refl)))
      (on-twenty-three 16 (<→≢ (5 , refl)))

    vanish₁₉ : (x : H 19 G.Cofiber) → x ≡ 0ₕ∙ 19
    vanish₁₉ = gap g 18 (on-thirty 17 (<→≢ (11 , refl)))
      (on-twenty-three 18 (<→≢ (3 , refl)))

  module Extension (null : (a : typ (S₊∙ 30)) → f .fst (g .fst a) ≡ pt (S₊∙ 16)) where
    private
      d : G.Cofiber →∙ S₊∙ 16
      d = cofiber-extension∙ (g .fst) (pt (S₊∙ 16)) (f .fst) (λ a → sym (null a))
      module D = PointedArrow d
      module L = LES.Sequence d ℤ/2 23
      module U = LES.Sequence d ℤ/2 31

      lower : F.Cofiber →∙ D.Cofiber
      lower = cofiber-map∙ (f .fst) (d .fst) inr (λ x → x) (λ _ → refl)

      restrict : (x : H 16 D.Cofiber) →
        coHomFun∙ 16 F.quotient (coHomFun∙ 16 lower x) ≡ coHomFun∙ 16 D.quotient x
      restrict x = Exact.Functor.compose ℤ/2 16 F.quotient lower x
        ∙ Exact.Functor.homotopy ℤ/2 16 (lower ∘∙ F.quotient) D.quotient (λ _ → refl) x

      gap₁₇ : (x : H 17 D.Cofiber) → x ≡ 0ₕ∙ 17
      gap₁₇ = gap d 16 vanish₁₆ (on-sixteen 16 (λ p → <→≢ (0 , refl) (sym p)))

      gap₁₈ : (x : H 18 D.Cofiber) → x ≡ 0ₕ∙ 18
      gap₁₈ = gap d 17 vanish₁₇ (on-sixteen 17 (λ p → <→≢ (1 , refl) (sym p)))

      gap₂₀ : (x : H 20 D.Cofiber) → x ≡ 0ₕ∙ 20
      gap₂₀ = gap d 19 vanish₁₉ (on-sixteen 19 (λ p → <→≢ (3 , refl) (sym p)))

      square-middle : (x : H 16 D.Cofiber) → coHomFun∙ 16 D.quotient x ≡ base
        → ¬ (SqRed⁺ 16 8 x ≡ 0ₕ∙ 24)
      square-middle x hx zero = D₁₆.detects first (coHomFun∙ 16 lower x)
        (λ q → P.fundamental-nonzero (sym hx ∙ sym (restrict x) ∙ q))
        (sym (SqRed⁺-natural 16 8 lower x) ∙ cong (coHomFun∙ 24 lower) zero
          ∙ IsGroupHom.pres1 (coHomHom∙ 24 lower .snd))

      square-upper : (y : H 23 G.Cofiber) → ¬ (y ≡ 0ₕ∙ 23)
        → ¬ (SqRed⁺ 24 8 (L.connecting .fst y) ≡ 0ₕ∙ 32)
      square-upper y nz zero = D₂₃.detects second y
        (λ p → nz (Restrict.At.kernel-zero 21 29 (<→≢ (7 , refl)) g y p))
        (U.connecting-injective-if-restriction-zero
          (λ x → cong (coHomFun∙ 31 d)
            (on-sixteen 30 (λ p → <→≢ (14 , refl) (sym p)) x)
            ∙ IsGroupHom.pres1 (coHomHom∙ 31 d .snd))
          (SqRed⁺ 23 8 y) (sym (Connecting.Sq-connecting d 23 8 y) ∙ zero))

      obstruction : Sq88 → (x : H 16 D.Cofiber) → coHomFun∙ 16 D.quotient x ≡ base → ⊥
      obstruction adem x hx = PT.rec isProp⊥
        (λ { (y , p) → square-upper y
          (λ q → square-middle x hx (sym p ∙ cong (L.connecting .fst) q
            ∙ IsGroupHom.pres1 (L.connecting .snd)))
          (cong (SqRed⁺ 24 8) p ∙ adem x (gap₁₇ _) (gap₁₈ _) (gap₂₀ _)) })
        (L.kernel-quotient-image-connecting (SqRed⁺ 16 8 x)
          (on-sixteen 23 (λ p → <→≢ (7 , refl) (sym p)) _))

    impossible : Sq88 → ⊥
    impossible adem = PT.rec isProp⊥ (λ { (x , hx) → obstruction adem x hx })
      (Exact.Exact.kernel-to-image d ℤ/2 16 base (vanish₁₆ _))
