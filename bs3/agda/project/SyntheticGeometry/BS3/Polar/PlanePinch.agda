{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Polar.PlanePinch where

-- Every map from the actual plane to a simply connected two-type
-- factors through this produced integral pinch.  Its double is null by
-- the literal degree-two attaching map, with the complete edge square.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (compPath→Square)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Homotopy.Connected
import Cubical.HITs.S1 as C
import Cubical.HITs.Susp as S
import Cubical.HITs.Pushout as P
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.Cellular.HomotopyDimension as D
import SyntheticGeometry.Cellular.BoundaryCochains as BC
import SyntheticGeometry.BS3.LowerGeometry.SpinKernel as K
import SyntheticGeometry.BS3.CircleDoubleCover as Double
open import SyntheticGeometry.BS3.ProjectivePlane using (Plane)
open import SyntheticGeometry.BS3.Polar.PlaneDoubleCofiber using (DoubleCone; plane-double-cofiber)

private
  meridian : C.S¹ → K.point ≡ Tr.∣ S.south ∣
  meridian x = cong Tr.∣_∣ (S.merid x)

  suspension-pinch : DoubleCone → S.Susp C.S¹
  suspension-pinch (P.inl _) = S.north
  suspension-pinch (P.inr _) = S.south
  suspension-pinch (P.push x i) = S.merid x i

  ordinary-pinch : DoubleCone → K.K
  ordinary-pinch = Tr.∣_∣ ∘ suspension-pinch

cone-pinch : DoubleCone → K.K
cone-pinch (P.inl _) = K.point
cone-pinch (P.inr _) = K.point
cone-pinch (P.push x i) = K.loop-circle .fst x i

private
  reduced-comparison : (x : DoubleCone) → cone-pinch x ≡ ordinary-pinch x
  reduced-comparison (P.inl _) = refl
  reduced-comparison (P.inr _) = meridian C.base
  reduced-comparison (P.push x i) = compPath→Square
    (sym (assoc (meridian x) (sym (meridian C.base)) (meridian C.base))
      ∙ cong (meridian x ∙_) (lCancel (meridian C.base))
      ∙ sym (rUnit (meridian x)) ∙ lUnit (meridian x)) i

  doubled-pinch : DoubleCone → K.K
  doubled-pinch (P.inl _) = K.point
  doubled-pinch (P.inr _) = K.point
  doubled-pinch (P.push x i) = K.loop-circle .fst (Double.double x) i

  double-comparison : (x : DoubleCone) → K.double (cone-pinch x) ≡ doubled-pinch x
  double-comparison (P.inl _) = refl
  double-comparison (P.inr _) = refl
  double-comparison (P.push x i) j =
    (K.loop-double (K.loop-circle .fst x)
      ∙ sym (K.circle-to-square (K.loop-circle .fst) K.loop-circle-point x)) j i

  doubled-null : (x : DoubleCone) → K.point ≡ doubled-pinch x
  doubled-null (P.inl x) = sym (K.loop-circle .fst x)
  doubled-null (P.inr _) = refl
  doubled-null (P.push x i) j = K.loop-circle .fst (Double.double x) (i ∨ ~ j)

cone-double-null : (x : DoubleCone) → K.point ≡ K.double (cone-pinch x)
cone-double-null x = doubled-null x ∙ sym (double-comparison x)

pinch : Plane → K.K
pinch = cone-pinch ∘ plane-double-cofiber .fst

double-null : (x : Plane) → K.point ≡ K.double (pinch x)
double-null x = cone-double-null (plane-double-cofiber .fst x)

module Factor {ℓ : Level} (Z : Pointed ℓ)
  (connected : isConnected 3 (typ Z)) (level-Z : isOfHLevel 4 (typ Z)) where
  private
    module N = BC.Normal Double.double (λ _ → tt) Z

    raw : (C.S¹ → pt Z ≡ pt Z) → S.Susp C.S¹ → typ Z
    raw k S.north = pt Z
    raw k S.south = pt Z
    raw k (S.merid x i) = k x i

    realize : (C.S¹ → pt Z ≡ pt Z) → K.K → typ Z
    realize k = Tr.rec level-Z (raw k)

    ordinary-computes : (k : C.S¹ → pt Z ≡ pt Z) (x : DoubleCone)
      → realize k (ordinary-pinch x) ≡ N.cocycle k x
    ordinary-computes k (P.inl _) = refl
    ordinary-computes k (P.inr _) = refl
    ordinary-computes k (P.push _ _) = refl

  cone : (f : DoubleCone → typ Z)
    → PT.∥ Σ[ g ∈ (K.K → typ Z) ] ((x : DoubleCone) → g (cone-pinch x) ≡ f x) ∥₁
  cone f = PT.map build
    (N.normalize (BC.dimension-null 1 D.circle Z connected)
      (BC.dimension-null 0 D.unit Z (isConnectedSubtr 2 1 connected)) f)
    where
    build : (Σ[ k ∈ (C.S¹ → pt Z ≡ pt Z) ] N.cocycle k ≡ f)
      → Σ[ g ∈ (K.K → typ Z) ] ((x : DoubleCone) → g (cone-pinch x) ≡ f x)
    build (k , h) = realize k , λ x → cong (realize k) (reduced-comparison x)
      ∙ ordinary-computes k x ∙ funExt⁻ h x

  plane : (f : Plane → typ Z)
    → PT.∥ Σ[ g ∈ (K.K → typ Z) ] ((x : Plane) → g (pinch x) ≡ f x) ∥₁
  plane f = PT.map
    (λ { (g , h) → g , λ x → h (plane-double-cofiber .fst x)
      ∙ cong f (retEq plane-double-cofiber x) })
    (cone (f ∘ invEq plane-double-cofiber))
