{-# OPTIONS --safe --cubical --guardedness #-}
module RankOne.CircleDelooping where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Path
open import Cubical.Foundations.Univalence
open import Cubical.Data.Sigma
open import Cubical.HITs.S1 using (S¹; base; _·_; isGroupoidS¹)
open import Cubical.HITs.Susp as S using (Susp; north; south; merid)
open import Cubical.HITs.Sn.Base using (S₊)
import Cubical.HITs.Sn.Properties as Sn
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.SetTruncation as St
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.ZCohomology.Base using (coHomK; coHom-pt; coHom)
import Cubical.ZCohomology.Properties as K

BU₁ : Type₀
BU₁ = coHomK 2

point : BU₁
point = coHom-pt 2

two-type : isOfHLevel 4 BU₁
two-type = Tr.isOfHLevelTrunc 4

simply-connected : isConnected 3 BU₁
simply-connected = K.isConnectedKn 1

-- The north-to-south meridian precedes the reversed reference meridian.
circle-loops : S¹ ≃ (point ≡ point)
circle-loops = compEquiv (invEquiv (Tr.truncIdempotent≃ 3 isGroupoidS¹)) K.Kn≃ΩKn+1

loop-at : S¹ → point ≡ point
loop-at = circle-loops .fst

positive-coordinate : (a : S¹) → loop-at a ≡ cong Tr.∣_∣ₕ (merid a ∙ sym (merid base))
positive-coordinate a = refl

loop-unit : loop-at base ≡ refl
loop-unit = K.Kn→ΩKn+10ₖ 1

loop-product : (x a : S¹) → loop-at (x · a) ≡ loop-at x ∙ loop-at a
loop-product = Sn.SuspS¹-hom

Universal : BU₁ → Type₀
Universal z = point ≡ z

universal-total : isContr (Σ BU₁ Universal)
universal-total = isContrSingl point

first-Chern : coHom 2 BU₁
first-Chern = St.∣ (λ z → z) ∣₂

-- The local coordinate records which direction the clutch acts in.
module Clutch {A : Type₀} (circle : A ≃ S¹) (t : A → A ≃ A)
  (rotation : (a x : A) → circle .fst (t a .fst x) ≡ circle .fst x · circle .fst a) where

  Family : Susp A → Type₀
  Family north = A
  Family south = A
  Family (merid a i) = ua (t a) i

  classifying-map : Susp A → BU₁
  classifying-map z = Tr.∣ S.suspFun (circle .fst) z ∣ₕ

  private
    clutch-map : Susp A → BU₁
    clutch-map north = point
    clutch-map south = point
    clutch-map (merid a i) = loop-at (circle .fst a) i

    cap : (z : Susp A) → clutch-map z ≡ classifying-map z
    cap north = refl
    cap south = cong Tr.∣_∣ₕ (merid base)
    cap (merid a i) j = Tr.∣ compPath-filler (merid (circle .fst a)) (sym (merid base)) (~ j) i ∣ₕ

    chart = compEquiv circle circle-loops

    square : (a x : A) → PathP (λ i → Universal (clutch-map (merid a i)))
      (chart .fst x) (chart .fst (t a .fst x))
    square a x = transport (sym (PathP≡compPath (chart .fst x) (loop-at (circle .fst a))
      (chart .fst (t a .fst x)))) (sym (cong loop-at (rotation a x)
        ∙ loop-product (circle .fst x) (circle .fst a)))

    read : (z : Susp A) → Family z → Universal (clutch-map z)
    read north = chart .fst
    read south = chart .fst
    read (merid a i) = ua→ {e = t a} {B = λ j → Universal (loop-at (circle .fst a) j)}
      {f₀ = chart .fst} {f₁ = chart .fst} (square a) i

    read-equiv : (z : Susp A) → isEquiv (read z)
    read-equiv = S.suspToPropElim (invEq circle base) (λ _ → isPropIsEquiv _) (chart .snd)

  pullback : (z : Susp A) → Family z ≃ Universal (classifying-map z)
  pullback z = compEquiv (read z , read-equiv z) (pathToEquiv (cong Universal (cap z)))
