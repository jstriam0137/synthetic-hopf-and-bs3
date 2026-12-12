{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module RelativeFiveSphereCover where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv; invIso)
open import Cubical.Data.Sigma using (map-×)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin; SphereSmashIso; ⋀S∙)
open import Cubical.HITs.Susp using (north; merid; toSuspPointed)
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom)
open import Cubical.Algebra.Group.Morphisms using (isSurjective)
open import HopfKernel.AttachmentKernel using (post-surjective)
open import HalfSmashAxisHomotopy using (horizontal)
import RelativeAxisSmash as Smash
import RelativeBottomAxes as A
import RelativeBottomAxisCancellation as H
import RelativeBottomCollapse as R

private
  term : {X : Type₀} → X → Unit
  term _ = tt
  module S = Smash.Axes (S₊∙ 2) (S₊∙ 3)
  join-chart = IsoSphereJoin 1 1
  z = Iso.inv join-chart
  unit = toSuspPointed (S₊∙ 3)
  u = fst unit
  Ω₄ : Pointed₀
  Ω₄ = A.North , refl
  a : S₊ 3 → S₊ 2
  a t = fst (H.horizontal (z t))
  b : S₊ 3 → A.North
  b t = snd (H.horizontal (z t))

  -- The K-axis is the ordinary suspension meridian, up to the
  -- reparametrization S³ ≃ S¹*S¹ used for the Whitehead attachment.
  b-meridian : (x : S₊ 3) → b x ≡ u x
  b-meridian x = A.clutch (z x) A.s₀ ∙ cong (λ t → merid t ∙ A.s₀) (Iso.sec join-chart x)

  product = map-× (idfun (S₊ 2)) u
  triangle : product ∘ S.bottom ≡ H.bottom
  triangle = funExt λ x → cong (x ,_) (snd unit)

  cell : P.cofib S.bottom → H.Half
  cell = P.Pushout→ term S.bottom term H.bottom (idfun _) (idfun _) product refl triangle

  meridian-connected : isConnectedFun 6 u
  meridian-connected = isConnectedσ 2 {A = S₊∙ 3} (sphereConnected 3)
  cell-connected : isConnectedFun 6 cell
  cell-connected = isConnectedPushout→ term S.bottom term H.bottom (idfun _) (idfun _) product refl triangle
    5 isConnectedId isConnectedId (isConnected-map-× {A = S₊ 2} 6 u meridian-connected)

  horiz = H.inc H.bottom ∘ H.horizontal
  square : cell ∘ S.vertical ≡ horiz ∘ z
  square = funExt (λ x → cong (λ v → H.inc H.bottom (north , v)) (sym (b-meridian x)))
    ∙ sym (horizontal Ω₄ a b (b-meridian (ptSn 3) ∙ snd unit))

  pure : S.Double → typ H.OneCone
  pure = P.Pushout→ term S.vertical term horiz z (idfun _) cell refl square
  pure-connected : isConnectedFun 6 pure
  pure-connected = isConnectedPushout→ term S.vertical term horiz z (idfun _) cell refl square 5
    (isEquiv→isConnected z (snd (isoToEquiv (invIso join-chart))) 5) isConnectedId cell-connected

  coordinate : S.Double ≃ S₊ 5
  coordinate = compEquiv S.double≃smash (isoToEquiv (SphereSmashIso 2 3))
  inner : S.Double
  inner = P.inr (P.inl tt)
  from-north : invEq coordinate (ptSn 5) ≡ inner
  from-north = cong (invEq coordinate)
    (sym (cong (fst coordinate) S.inner→outer ∙ snd (⋀S∙ 2 3))) ∙ retEq coordinate inner

  to-U : S.Double → typ R.C
  to-U = fst A.cover ∘ fst H.to-axes ∘ pure

  to-U-connected : isConnectedFun 6 to-U
  to-U-connected = isConnectedComp (fst A.cover) (fst H.to-axes ∘ pure) 6
    (isConnectedFunSubtr 6 1 (fst A.cover) A.cover-connected)
    (isConnectedComp (fst H.to-axes) pure 6 (isEquiv→isConnected _ (snd H.to-axes) 6) pure-connected)

-- An untruncated map with an actual north-pole path.
spherical-cover : S₊∙ 5 →∙ R.C
fst spherical-cover = to-U ∘ invEq coordinate
snd spherical-cover = cong to-U from-north

cover-connected : isConnectedFun 6 (fst spherical-cover)
cover-connected = isConnectedComp to-U (invEq coordinate) 6 to-U-connected
  (isEquiv→isConnected _ (snd (invEquiv coordinate)) 6)

cover-onto : isSurjective (π'∘∙Hom 4 spherical-cover)
cover-onto = post-surjective {A = S₊∙ 5} {B = R.C} 4 spherical-cover cover-connected
