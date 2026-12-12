{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module StemSeven.JamesBottomCover where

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
import HalfSmashAxisHomotopy as Erase
import StemSeven.JamesBottomSmash as Smash
import StemSeven.JamesBottomAxes as A
import StemSeven.JamesBottomCancel as H
import StemSeven.JamesBottomCollapse as R

private
  term : {X : Type₀} → X → Unit
  term _ = tt
  module S = Smash.Axes (S₊∙ 4) (S₊∙ 7)
  join-chart = IsoSphereJoin 3 3
  z = Iso.inv join-chart
  unit = toSuspPointed (S₊∙ 7)
  u = fst unit
  Ω₈ : Pointed₀
  Ω₈ = A.North , refl
  a : S₊ 7 → S₊ 4
  a t = fst (H.horizontal (z t))
  b : S₊ 7 → A.North
  b t = snd (H.horizontal (z t))

  -- The K-axis is the ordinary suspension meridian, up to the
  -- reparametrization S³ ≃ S³*S³ used for the Whitehead attachment.
  b-meridian : (x : S₊ 7) → b x ≡ u x
  b-meridian x = A.clutch (z x) A.s₀ ∙ cong (λ t → merid t ∙ A.s₀) (Iso.sec join-chart x)

  product = map-× (idfun (S₊ 4)) u
  triangle : product ∘ S.bottom ≡ H.bottom
  triangle = funExt λ x → cong (x ,_) (snd unit)

  cell : P.cofib S.bottom → H.Half
  cell = P.Pushout→ term S.bottom term H.bottom (idfun _) (idfun _) product refl triangle

  meridian-connected : isConnectedFun 14 u
  meridian-connected = isConnectedσ 6 {A = S₊∙ 7} (sphereConnected 7)
  cell-connected : isConnectedFun 14 cell
  cell-connected = isConnectedPushout→ term S.bottom term H.bottom (idfun _) (idfun _) product refl triangle
    13 isConnectedId isConnectedId (isConnected-map-× {A = S₊ 4} 14 u meridian-connected)

  horiz = H.inc H.bottom ∘ H.horizontal
  square : cell ∘ S.vertical ≡ horiz ∘ z
  square = funExt (λ x → cong (λ v → H.inc H.bottom (north , v)) (sym (b-meridian x)))
    ∙ sym (cong fst (Erase.Axes.erase-first (S₊ 4 , a (ptSn 7)) Ω₈ 6 (a , refl) (b , b-meridian (ptSn 7) ∙ snd unit)))

  pure : S.Double → typ H.OneCone
  pure = P.Pushout→ term S.vertical term horiz z (idfun _) cell refl square
  pure-connected : isConnectedFun 14 pure
  pure-connected = isConnectedPushout→ term S.vertical term horiz z (idfun _) cell refl square 13
    (isEquiv→isConnected z (snd (isoToEquiv (invIso join-chart))) 13) isConnectedId cell-connected

  coordinate : S.Double ≃ S₊ 11
  coordinate = compEquiv S.double≃smash (isoToEquiv (SphereSmashIso 4 7))
  inner : S.Double
  inner = P.inr (P.inl tt)
  from-north : invEq coordinate (ptSn 11) ≡ inner
  from-north = cong (invEq coordinate)
    (sym (cong (fst coordinate) S.inner→outer ∙ snd (⋀S∙ 4 7))) ∙ retEq coordinate inner

  to-U : S.Double → typ R.C
  to-U = fst A.cover ∘ fst H.to-axes ∘ pure

  to-U-connected : isConnectedFun 14 to-U
  to-U-connected = isConnectedComp (fst A.cover) (fst H.to-axes ∘ pure) 14
    (isConnectedFunSubtr 14 1 (fst A.cover) A.cover-connected)
    (isConnectedComp (fst H.to-axes) pure 14 (isEquiv→isConnected _ (snd H.to-axes) 14) pure-connected)

-- An untruncated map with an actual north-pole path.
spherical-cover : S₊∙ 11 →∙ R.C
fst spherical-cover = to-U ∘ invEq coordinate
snd spherical-cover = cong to-U from-north

cover-connected : isConnectedFun 14 (fst spherical-cover)
cover-connected = isConnectedComp to-U (invEq coordinate) 14 to-U-connected
  (isEquiv→isConnected _ (snd (invEquiv coordinate)) 14)

cover-onto : isSurjective (π'∘∙Hom 10 spherical-cover)
cover-onto = post-surjective {A = S₊∙ 11} {B = R.C} 10 spherical-cover (isConnectedFunSubtr 12 2 _ cover-connected)
