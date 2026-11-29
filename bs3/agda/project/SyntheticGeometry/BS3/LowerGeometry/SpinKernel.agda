{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.LowerGeometry.SpinKernel where

-- The two-type doubling kernel is constructed from the native integral
-- coefficient.  Its complete loop space is the literal circle double
-- cover, so both the two-element loop count and the groupoid bound are
-- produced here.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Path
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Univalence
open import Cubical.Data.Bool using (Bool; isSetBool)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.S1 as C
open import Cubical.ZCohomology.Base using (coHomK; coHomK-ptd)
open import Cubical.ZCohomology.GroupStructure using (_+ₖ_; 0ₖ; ∙≡+₂)
import Cubical.ZCohomology.Properties as Integral
import SyntheticGeometry.Cellular.CirclePairing as CP
import SyntheticGeometry.BS3.CircleDoubleCover as Double
open import SyntheticGeometry.BS3.Polar.CircleTruncation using (circle-unit)
open import SyntheticGeometry.BS3.Cellular.FiberCoordinates using (coordinate-fiber)

private
  variable ℓ ℓ' : Level

wave-double : {Y : Pointed ℓ} (u : typ (Ω (Ω Y))) (z : C.S¹)
  → CP.wave u (Double.double z) ≡ CP.wave (u ∙ u) z
wave-double u C.base = refl
wave-double u (C.loop i) j = cong-∙ (CP.wave u) C.loop C.loop j i

circle-to-square : {Y : Pointed ℓ} (f : C.S¹ → typ (Ω Y)) (p : f C.base ≡ refl)
  → (z : C.S¹) → f (Double.double z) ≡ f z ∙ f z
circle-to-square f p z = hom (Double.double z) ∙ wave-double k z
  ∙ CP.wave-sum k k z ∙ cong₂ _∙_ (sym (hom z)) (sym (hom z))
  where
  m = cong f C.loop
  k = sym p ∙ (m ∙ p)
  face : m ∙ p ≡ p ∙ k
  face = lUnit (m ∙ p) ∙ cong (_∙ (m ∙ p)) (sym (rCancel p))
    ∙ sym (assoc p (sym p) (m ∙ p))
  hom : (z : C.S¹) → f z ≡ CP.wave k z
  hom = CP.wave-from-generator f k p face

K : Type₀
K = coHomK 2
point : K
point = 0ₖ 2
K-connected : isConnected 3 K
K-connected = Integral.isConnectedKn 1
K-level : isOfHLevel 4 K
K-level = Tr.isOfHLevelTrunc 4

double : K → K
double x = x +ₖ x
Kernel : Type₀
Kernel = fiber double point
origin : Kernel
origin = point , refl

kernel-connected : isConnected 2 Kernel
kernel-connected = isConnectedFunCancel' double (λ _ → tt) 2
  (isConnected→isConnectedFun 3 K-connected)
  (isConnected→isConnectedFun 2 (isConnectedSubtr 2 1 K-connected)) point

loop-circle : C.S¹ ≃ (point ≡ point)
loop-circle = circle-unit (C.S¹ , C.base) PT.∣ idEquiv C.S¹ ∣₁ .fst
loop-circle-point : loop-circle .fst C.base ≡ refl
loop-circle-point = circle-unit (C.S¹ , C.base) PT.∣ idEquiv C.S¹ ∣₁ .snd

square : (point ≡ point) → (point ≡ point)
square p = p ∙ p

abstract
  square-kernel-two : fiber square refl ≃ Bool
  square-kernel-two = compEquiv
    (invEquiv (compEquiv
      (coordinate-fiber Double.double square loop-circle loop-circle
        (circle-to-square (loop-circle .fst) loop-circle-point) C.base)
      (pathToEquiv (cong (fiber square) loop-circle-point))))
    Double.double-fiber

loop-fibre : {X : Type ℓ} {Y : Type ℓ'} (f : X → Y) (x : X)
  → Iso (Path (fiber f (f x)) (x , refl) (x , refl))
    (fiber (cong f :> ((x ≡ x) → f x ≡ f x)) refl)
Iso.fun (loop-fibre f x) q = cong fst q , (λ j i → q i .snd j)
Iso.inv (loop-fibre f x) (p , h) i = p i , (λ j → h j i)
Iso.sec (loop-fibre f x) z = refl
Iso.ret (loop-fibre f x) q = refl

loop-double : (p : point ≡ point) → cong double p ≡ square p
loop-double p = sym (∙≡+₂ 0 p p)

abstract
  kernel-loops : (origin ≡ origin) ≃ Bool
  kernel-loops = compEquiv (isoToEquiv (loop-fibre double point))
    (compEquiv
      (coordinate-fiber (cong double :> ((point ≡ point) → point ≡ point)) square
        (idEquiv (point ≡ point)) (idEquiv (point ≡ point)) loop-double refl)
      square-kernel-two)

  kernel-is-groupoid : isGroupoid Kernel
  kernel-is-groupoid x y = Tr.rec isPropIsSet
    (λ p → Tr.rec isPropIsSet
      (λ q → subst (λ y → isSet (x ≡ y)) q
        (subst (λ x → isSet (x ≡ origin)) p
          (isOfHLevelRespectEquiv 2 (invEquiv kernel-loops) isSetBool)))
      (isConnectedPath 1 kernel-connected origin y .fst))
    (isConnectedPath 1 kernel-connected origin x .fst)

  kernel-loops-at : (x : Kernel) → PT.∥ (x ≡ x) ≃ Bool ∥₁
  kernel-loops-at x = Tr.rec PT.squash₁
    (λ p → PT.∣ subst (λ x → (x ≡ x) ≃ Bool) p kernel-loops ∣₁)
    (isConnectedPath 1 kernel-connected origin x .fst)
