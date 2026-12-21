{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SqEightFactor where

-- A product detected by two eighth squares cannot factor through
-- a cohomologically trivial right map into a space with the indicated
-- cohomology gaps. The two cofibers of the comparison square replace
-- the bottom sphere in the usual three-cell argument.
import HopfInvariantOne.Geometry.CohomologyConnectingSquare as Square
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
  (module PointedArrow; cofiber-map∙)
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

  on-eighteen = Sphere.Initial.other-degree 17
  on-twenty-five = Sphere.Initial.other-degree 24
  on-thirty-two = Sphere.Initial.other-degree 31

Sq88 : Type₁
Sq88 = {X : Pointed₀} (x : H 18 X)
  → SqRed⁺ 18 1 x ≡ 0ₕ∙ 19
  → SqRed⁺ 18 2 x ≡ 0ₕ∙ 20
  → SqRed⁺ 18 4 x ≡ 0ₕ∙ 22
  → SqRed⁺ 26 8 (SqRed⁺ 18 8 x) ≡ 0ₕ∙ 34

module Test (f : S₊∙ 25 →∙ S₊∙ 18) (g : S₊∙ 32 →∙ S₊∙ 25)
  {i : 8 ≤ 18} {j : 8 ≤ 25}
  (first : Witness (PointedArrow.Cofiber f) 18 8 i)
  (second : Witness (PointedArrow.Cofiber g) 25 8 j) where

  private
    module F = PointedArrow f
    module G = PointedArrow g
    module D₁₈ = Detect.At 16 24 8 (7 , refl) i f
    module D₂₅ = Detect.At 23 31 8 (7 , refl) j g
    module P = Parity.Sphere 16
    base : H 18 (S₊∙ 18)
    base = ST.∣ P.I.fundamental ∣₂

    vanish₁₈ : (x : H 18 G.Cofiber) → x ≡ 0ₕ∙ 18
    vanish₁₈ = gap g 17 (on-thirty-two 16 (<→≢ (14 , refl)))
      (on-twenty-five 17 (<→≢ (6 , refl)))

    vanish₁₉ : (x : H 19 G.Cofiber) → x ≡ 0ₕ∙ 19
    vanish₁₉ = gap g 18 (on-thirty-two 17 (<→≢ (13 , refl)))
      (on-twenty-five 18 (<→≢ (5 , refl)))

    vanish₂₁ : (x : H 21 G.Cofiber) → x ≡ 0ₕ∙ 21
    vanish₂₁ = gap g 20 (on-thirty-two 19 (<→≢ (11 , refl)))
      (on-twenty-five 20 (<→≢ (3 , refl)))

  module Through {A : Pointed₀}
    (a : S₊∙ 32 →∙ A) (u : A →∙ S₊∙ 18)
    (commutes : (x : typ (S₊∙ 32)) → fst f (fst g x) ≡ fst u (fst a x))
    (kill : (x : H 32 A) → coHomFun∙ 32 a x ≡ 0ₕ∙ 32)
    (zero₁₈ : (x : H 18 A) → x ≡ 0ₕ∙ 18)
    (zero₁₉ : (x : H 19 A) → x ≡ 0ₕ∙ 19)
    (zero₂₁ : (x : H 21 A) → x ≡ 0ₕ∙ 21)
    (zero₂₅ : (x : H 25 A) → x ≡ 0ₕ∙ 25) where
    private
      module B = PointedArrow u
      module M = Square.At g u a f commutes
      d = M.map
      module D = PointedArrow d
      module L = LES.Sequence d ℤ/2 25
      module U = LES.Sequence d ℤ/2 33
      module R = LES.Sequence u ℤ/2 32
      module T = LES.Sequence g ℤ/2 32
      lower : F.Cofiber →∙ D.Cofiber
      lower = cofiber-map∙ (fst f) (fst d) inr inr (λ _ → refl)

      restrict : (x : H 18 D.Cofiber) →
        coHomFun∙ 18 F.quotient (coHomFun∙ 18 lower x) ≡
          coHomFun∙ 18 B.quotient (coHomFun∙ 18 D.quotient x)
      restrict x = Exact.Functor.compose ℤ/2 18 F.quotient lower x
        ∙ Exact.Functor.homotopy ℤ/2 18 (lower ∘∙ F.quotient) (D.quotient ∘∙ B.quotient) (λ _ → refl) x
        ∙ sym (Exact.Functor.compose ℤ/2 18 B.quotient D.quotient x)

      -- The additional cell may meet degree 33. Naturality, rather
      -- than a gap there, ensures that the second square survives.
      top : (x : H 33 B.Cofiber) → coHomFun∙ 33 d x ≡ 0ₕ∙ 33
      top x = PT.rec (ST.squash₂ _ _) (λ { (v , t) →
        cong (coHomFun∙ 33 d) (sym t) ∙ M.In.connecting-square ℤ/2 32 v
        ∙ cong (fst T.connecting) (kill v) ∙ IsGroupHom.pres1 (snd T.connecting) })
        (R.kernel-quotient-image-connecting x (on-eighteen 32 (λ p → <→≢ (14 , refl) (sym p)) _))

      gap₁₉ : (x : H 19 D.Cofiber) → x ≡ 0ₕ∙ 19
      gap₁₉ = gap d 18 vanish₁₈ (gap u 18 zero₁₈ (on-eighteen 18 (λ p → <→≢ (0 , refl) (sym p))))

      gap₂₀ : (x : H 20 D.Cofiber) → x ≡ 0ₕ∙ 20
      gap₂₀ = gap d 19 vanish₁₉ (gap u 19 zero₁₉ (on-eighteen 19 (λ p → <→≢ (1 , refl) (sym p))))

      gap₂₂ : (x : H 22 D.Cofiber) → x ≡ 0ₕ∙ 22
      gap₂₂ = gap d 21 vanish₂₁ (gap u 21 zero₂₁ (on-eighteen 21 (λ p → <→≢ (3 , refl) (sym p))))

      square-middle : (x : H 18 D.Cofiber) → coHomFun∙ 18 B.quotient (coHomFun∙ 18 D.quotient x) ≡ base
        → ¬ (SqRed⁺ 18 8 x ≡ 0ₕ∙ 26)
      square-middle x hx zero = D₁₈.detects first (coHomFun∙ 18 lower x)
        (λ q → P.fundamental-nonzero (sym hx ∙ sym (restrict x) ∙ q))
        (sym (SqRed⁺-natural 18 8 lower x) ∙ cong (coHomFun∙ 26 lower) zero
          ∙ IsGroupHom.pres1 (coHomHom∙ 26 lower .snd))

      square-upper : (y : H 25 G.Cofiber) → ¬ (y ≡ 0ₕ∙ 25)
        → ¬ (SqRed⁺ 26 8 (L.connecting .fst y) ≡ 0ₕ∙ 34)
      square-upper y nz zero = D₂₅.detects second y
        (λ p → nz (Restrict.At.kernel-zero 23 31 (<→≢ (7 , refl)) g y p))
        (U.connecting-injective-if-restriction-zero
          top
          (SqRed⁺ 25 8 y) (sym (Connecting.Sq-connecting d 25 8 y) ∙ zero))

      obstruction : Sq88 → (x : H 18 D.Cofiber) → coHomFun∙ 18 B.quotient (coHomFun∙ 18 D.quotient x) ≡ base → ⊥
      obstruction adem x hx = PT.rec isProp⊥
        (λ { (y , p) → square-upper y
          (λ q → square-middle x hx (sym p ∙ cong (L.connecting .fst) q
            ∙ IsGroupHom.pres1 (L.connecting .snd)))
          (cong (SqRed⁺ 26 8) p ∙ adem x (gap₁₉ _) (gap₂₀ _) (gap₂₂ _)) })
        (L.kernel-quotient-image-connecting (SqRed⁺ 18 8 x)
          (gap u 25 zero₂₅ (on-eighteen 25 (λ p → <→≢ (7 , refl) (sym p))) _))

    abstract
      impossible : Sq88 → ⊥
      impossible adem = PT.rec isProp⊥ (λ { (y , p) →
        PT.rec isProp⊥ (λ { (x , q) → obstruction adem x (cong (coHomFun∙ 18 B.quotient) q ∙ p) })
          (Exact.Exact.kernel-to-image d ℤ/2 18 y (vanish₁₈ _)) })
        (Exact.Exact.kernel-to-image u ℤ/2 18 base (zero₁₈ _))
