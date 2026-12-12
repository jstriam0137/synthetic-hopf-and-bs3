{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.JamesPairing where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Connected
import StemSeven.JamesBottomCover as K

private
  module JamesProductCover where
    -- Compute the given spherical cover on its Cartesian product chart.

    open import Cubical.Foundations.Function using (_∘_; idfun)
    open import Cubical.Foundations.Equiv
    open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv; invIso)
    open import Cubical.Data.Sigma using (map-×)
    open import Cubical.Data.Unit using (Unit; tt)
    open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
    open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin; SphereSmashIso; ⋀S∙)
    open import Cubical.HITs.Susp using (north; merid; toSuspPointed)
    open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
    open import Cubical.Homotopy.Group.Base using (π'∘∙Hom)
    open import Cubical.Algebra.Group.Morphisms using (isSurjective)
    open import HopfKernel.AttachmentKernel using (post-surjective)
    import HalfSmashAxisHomotopy as Erase
    import StemSeven.JamesBottomSmash as Smash
    import StemSeven.JamesBottomAxes as A
    import StemSeven.JamesBottomCancel as H
    import StemSeven.JamesBottomCollapse as R

    import StemSeven.JamesBottomLift as L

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
      -- reparametrization S⁷ ≃ S³*S³ used for the Whitehead attachment.
      b-meridian : (x : S₊ 7) → b x ≡ u x
      b-meridian x = A.clutch (z x) A.s₀ ∙ cong (λ t → merid t ∙ A.s₀) (Iso.sec join-chart x)

      product = map-× (idfun (S₊ 4)) u
      triangle : product ∘ S.bottom ≡ H.bottom
      triangle = funExt λ x → cong (x ,_) (snd unit)

      cell : P.cofib S.bottom → H.Half
      cell = P.Pushout→ term S.bottom term H.bottom (idfun _) (idfun _) product refl triangle

      horiz = H.inc H.bottom ∘ H.horizontal
      square : cell ∘ S.vertical ≡ horiz ∘ z
      square = funExt (λ x → cong (λ v → H.inc H.bottom (north , v)) (sym (b-meridian x)))
        ∙ sym (cong fst (Erase.Axes.erase-first (S₊ 4 , a (ptSn 7)) Ω₈ 6
          (a , refl) (b , b-meridian (ptSn 7) ∙ snd unit)))

      pure : S.Double → typ H.OneCone
      pure = P.Pushout→ term S.vertical term horiz z (idfun _) cell refl square
      coordinate : S.Double ≃ S₊ 11
      coordinate = compEquiv S.double≃smash (isoToEquiv (SphereSmashIso 4 7))
      to-U : S.Double → typ R.C
      to-U = fst A.cover ∘ fst H.to-axes ∘ pure

    pair : S₊ 4 → S₊ 7 → S₊ 11
    pair x y = fst coordinate (P.inr (P.inr (x , y)))

    point : S₊ 4 → S₊ 7 → typ L.Q.fib
    point x y = P.inr x , u y

    abstract
      on-pair : (x : S₊ 4) (y : S₊ 7) →
        fst K.spherical-cover (pair x y) ≡ P.inr (point x y)
      on-pair x y = cong to-U (retEq coordinate (P.inr (P.inr (x , y))))
        ∙ cong (fst R.quote-bottom) (retEq A.flatten (point x y))

-- Pull the suspension of the relative mixed loop back to S⁴ × S⁸.
-- Normalizing both poles turns the answer into the ordinary cross cup.
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn)
open import Cubical.HITs.Susp using (north; south; merid; toSusp)
import Cubical.HITs.James.Base as W
import Cubical.HITs.James.Inductive.Base as Iw
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Truncation as Tr
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.Properties using (isConnectedKn)
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣ₖ_)
open import Cubical.ZCohomology.RingStructure.RingLaws using (⌣ₖ-0ₖ)
open import Cubical.ZCohomology.GroupStructure using (0ₖ; rUnitₖ)
import StemSeven.JamesDimension as D
import StemSeven.JamesReading as J
import StemSeven.JamesProduct as T
import StemSeven.JamesMixedCup as M
import StemSeven.JamesMixedBoundary as C

coordinates : S₊ 4 × S₊ 8 → S₊ 12
coordinates (x , north) = north
coordinates (x , south) = south
coordinates (x , merid y i) = merid (JamesProductCover.pair x y) i

private
  σ = toSusp (S₊∙ 7)
  e = J.J₂.C≃J₂
  chart = J.J₂.Stage.𝕁₂≃P[X×X←X⋁X→X]
  one : S₊ 4 → J.J₂.Stage.𝕁 1
  one x = x Iw.∷ Iw.[]
  two : S₊ 4 → S₊ 4 → J.J₂.Stage.𝕁 2
  two x y = x Iw.∷ one y
  bottom-equiv : (x : S₊ 4) → fst e (P.inr x) ≡ Iw.incl (one x)
  bottom-equiv x = cong (invEq chart ∘ fst J.J₂.M≃J₂push) (retEq J.J₂.M≃C (P.inr x))
    ∙ retEq chart (Iw.incl (one x))
  read₂ : J.J₂.Stage.𝕁 2 → W.James (S₊∙ 4)
  read₂ w = T.as-words (Iw.incl w)
  two-read : (x y : S₊ 4) → read₂ (two x y) ≡ x W.∷ y W.∷ W.[]
  two-read x y = cong T.as-words (Iw.unit (two x y))
    ∙ T.three-letters-agree (ptSn 4 , x , y) ∙ sym (W.unit (x W.∷ y W.∷ W.[]))
  one-read : (x : S₊ 4) → read₂ (Iw.incl (one x)) ≡ x W.∷ W.[]
  one-read x = cong read₂ (Iw.unit (one x)) ∙ two-read (ptSn 4) x ∙ sym (W.unit (x W.∷ W.[]))

  abstract
    linear : (x : S₊ 4) → M.linear (P.inr x) ≡ Tr.∣ x ∣ₕ
    linear x = cong T.linear (cong read₂ (bottom-equiv x) ∙ one-read x) ∙ rUnitₖ 4 _

  F : S₊ 4 → S₊ 8 → coHomK 12
  F x v = _⌣ₖ_ {n = 4} {m = 8} (M.linear (P.inr x)) Tr.∣ v ∣ₕ

  vanish : (x : S₊ 4) → F x north ≡ 0ₖ 12
  vanish x = ⌣ₖ-0ₖ 4 8 (M.linear (P.inr x))

  abstract
    coherent : (h : M.Trivialization) →
      PT.∥ ((x : S₊ 4) → h (P.inr x) ≡ vanish x) ∥₁
    coherent h = D.dim-sphere (λ x → h (P.inr x) ≡ vanish x) (λ x →
      isConnectedSubtr 5 6 (isConnectedPath 11 (isConnectedPath 12 (isConnectedKn 11) _ _) _ _))

  module At (h : M.Trivialization) (ext : M.Extension h) where
    L : S₊ 11 → typ M.K
    L = fst (fst ext) ∘ fst K.spherical-cover

    loop : ((x : S₊ 4) → h (P.inr x) ≡ vanish x) →
      (x : S₊ 4) (y : S₊ 7) →
      L (JamesProductCover.pair x y) ≡ (sym (vanish x) ∙∙ cong (F x) (σ y) ∙∙ vanish x)
    loop agree x y = cong (fst (fst ext)) (JamesProductCover.on-pair x y)
      ∙ snd ext (JamesProductCover.point x y)
      ∙ cong (λ p → sym p ∙∙ cong (F x) (σ y) ∙∙ vanish x) (agree x)

    collapse : S₊ 8 → S₊ 8
    collapse north = north
    collapse south = north
    collapse (merid y i) = σ y i

    straighten : (v : S₊ 8) → v ≡ collapse v
    straighten north = refl
    straighten south = sym (merid (ptSn 7))
    straighten (merid y i) k = compPath-filler (merid y) (sym (merid (ptSn 7))) k i

    normalize : ((x : S₊ 4) → h (P.inr x) ≡ vanish x) →
      (x : S₊ 4) (v : S₊ 8) → F x (collapse v) ≡ C.deloop L (coordinates (x , v))
    normalize agree x north = vanish x
    normalize agree x south = vanish x
    normalize agree x (merid y i) k = (_▷_
      {A = λ j → vanish x j ≡ vanish x j} {a₀ = cong (F x) (σ y)}
      (doubleCompPath-filler (sym (vanish x)) (cong (F x) (σ y)) (vanish x)) (sym (loop agree x y))) k i

cross : S₊ 4 × S₊ 8 → coHomK 12
cross (x , y) = _⌣ₖ_ {n = 4} {m = 8} Tr.∣ x ∣ₕ Tr.∣ y ∣ₕ

abstract
  product : (h : M.Trivialization) (ext : M.Extension h) →
    PT.∥ C.deloop (At.L h ext) ∘ coordinates ≡ cross ∥₁
  product h ext = PT.map (λ agree → funExt λ { (x , v) →
    sym (At.normalize h ext agree x v) ∙ cong (F x) (sym (At.straighten h ext v))
      ∙ cong (λ y → _⌣ₖ_ {n = 4} {m = 8} y Tr.∣ v ∣ₕ) (linear x) }) (coherent h)
