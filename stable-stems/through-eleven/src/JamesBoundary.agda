{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module JamesBoundary where

-- The remaining axis of the relative James quotient is covered by
-- one projected loop boundary.  We test against the 14-truncation
-- of the cofiber of that class instead of assuming a chart for it.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.HLevels using (isOfHLevel)
open import Cubical.Foundations.Equiv using (_≃_; equivToIso; invEq; retEq; secEq; invEquiv)
open import Cubical.Foundations.Isomorphism using (Iso; invIso; isoToEquiv)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
open import Cubical.HITs.Susp using (toSuspPointed)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'∘∙Hom)
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Algebra.Group.Morphisms using (isSurjective; isInIm; isInKer)
open import StemSeven.JamesDimension using (Dimension)
import SyntheticGeometry.Cellular.HomotopyDimension as Dim
import StemSeven.JamesBottomLift as J
import StemSeven.JamesBottomAxes as A
import StemSeven.JamesBottomCancel as H
import StemSeven.JamesBottomCollapse as B
import StemSeven.JamesBottomCover as Cover
import JamesDetection14 as Test

private
  loops = Ω (S₊∙ 8)

  -- The north vertex of the flattened fibre.
  vertex : S₊ 4 → typ loops → typ J.Q.fib
  vertex x p = P.inr x , p

  axis : loops →∙ J.Q.fib
  axis = vertex (pt (S₊∙ 4)) , refl

  dim4 : Dimension 12 (S₊ 4)
  dim4 = Dim.weaken (Dim.weaken (Dim.weaken (Dim.weaken
    (Dim.weaken (Dim.weaken (Dim.weaken (Dim.weaken (Dim.sphere 4))))))))

  dim7 : Dimension 12 A.K
  dim7 = Dim.along-equiv (isoToEquiv (invIso (IsoSphereJoin 3 3)))
    (Dim.weaken (Dim.weaken (Dim.weaken (Dim.weaken (Dim.weaken (Dim.sphere 7))))))

  dim11 : Dimension 12 (S₊ 11)
  dim11 = Dim.weaken (Dim.sphere 11)

-- The 15-connected covering of the relative quotient first removes
-- the bottom, then cones off the horizontal copy of S³ * S³.
module Relative {Y : Type₀} (cy : isConnected 15 Y) (ly : isOfHLevel 16 Y) (y : Y)
                (f : typ B.C → Y) where
  private
    module V = Test.Test cy ly y
    onAxes = f ∘ fst A.cover
    cone = onAxes ∘ fst H.to-axes
    half : H.Half → Y
    half n = cone (P.inr n)
    horizontal = H.inc H.bottom ∘ H.horizontal

    abstract
      vertex-law : (x : S₊ 4) (p : typ loops) →
        half (P.inr (x , p)) ≡ f (fst B.quote-bottom (vertex x p))
      vertex-law x p = cong (f ∘ fst B.quote-bottom) (retEq A.flatten (vertex x p))

      over-axes : V.Null cone → V.Null onAxes
      over-axes h a = cong onAxes (sym (secEq H.to-axes a)) ∙ h (invEq H.to-axes a)

      over-cover : V.Null onAxes → V.Null f
      over-cover = Iso.inv (elim.isIsoPrecompose (fst A.cover) 15
        (λ v → (f v ≡ y) , Cubical.Foundations.HLevels.isOfHLevelPath' 15 ly _ _)
        A.cover-connected)

  abstract
    detect : V.Null (f ∘ fst B.quote-bottom ∘ fst axis) → T.∥ V.Null f ∥₁
    detect h = T.rec T.squash₁ (λ v → T.rec T.squash₁
      (λ a → T.map (λ b → over-cover (over-axes b))
        (V.Cone.low horizontal A.k₀ cone a dim7))
      (V.Cone.low H.bottom (pt (S₊∙ 4)) half
        (λ { (x , p) → vertex-law x p ∙ v x p }) dim4))
      (V.product (λ x p → f (fst B.quote-bottom (vertex x p))) h)

open import HopfInvariantOne.Geometry.FiberSquareNaturality using (boundary)
open import HopfInvariantOne.Geometry.BoundaryFiber using (module BoundaryFiber)

-- Any S⁷-fibration S¹⁵ → S⁸ will do. In particular no choice of
-- orientation of the octonionic fibration enters the argument.
module On (σ : S₊∙ 15 →∙ S₊∙ 8) (chart : π'LES.fib σ ≃∙ S₊∙ 7) where
  private
    module K = BoundaryFiber σ
    β = boundary σ
    module L = π'LES β
    φ = K.canonical-equivalence
    π : L.fib →∙ loops
    π = fst , refl
    top = ≃∙map (invEquiv∙ φ) ∘∙ toSuspPointed (S₊∙ 14)

    abstract
      fibre-connected : isConnected 15 (typ L.fib)
      fibre-connected = isConnectedRetractFromIso 15 (equivToIso (fst φ))
        (isConnectedPath 15 {A = S₊ 15} (sphereConnected 15) _ _)

      top-connected : isConnectedFun 15 (fst top)
      top-connected = isConnectedComp _ _ 15
        (isEquiv→isConnected _ (snd (invEquiv (fst φ))) 15)
        (isConnectedFunSubtr 15 13 _ (isConnectedσ 13 {A = S₊∙ 14} (sphereConnected 14)))

  sphere : S₊∙ 14 →∙ J.Q.fib
  sphere = axis ∘∙ (π ∘∙ top)

  abstract
    detect : {Y : Type₀} → (cy : isConnected 15 Y) → (ly : isOfHLevel 16 Y) → (y : Y) →
      (f : typ B.C → Y) → ((t : S₊ 14) → f (fst B.quote-bottom (fst sphere t)) ≡ y) →
      T.∥ ((v : typ B.C) → f v ≡ y) ∥₁
    detect {Y} cy ly y f h = T.rec T.squash₁ (Relative.detect cy ly y f)
      (Test.Test.family cy ly y (fst β) (pt (π'LES.fib σ)) (fst chart) fibre-connected
        g (Iso.inv (elim.isIsoPrecompose (fst top) 15
          (λ v → (g (fst v) ≡ y) , Cubical.Foundations.HLevels.isOfHLevelPath' 15 ly _ _)
          top-connected) h))
      where
      g : typ loops → Y
      g = f ∘ fst B.quote-bottom ∘ fst axis

  -- Projecting the chosen representative to the second James
  -- stage is literally constant. Exactness then gives a boundary,
  -- without comparing the LES conventions for loop adjunction.
  abstract
    over-boundary : (a : π' 14 (S₊∙ 14)) →
      isInIm (J.Q.B→fib 13) (fst (π'∘∙Hom 13 sphere) a)
    over-boundary a = J.Q.Ker-fib→A⊂Im-B→fib 13 _ (zero a)
      where
      zero : (x : π' 14 (S₊∙ 14)) → isInKer (J.Q.fib→A 13) (fst (π'∘∙Hom 13 sphere) x)
      zero = ST.elim (λ _ → ST.isSetPathImplicit) λ u → cong ∣_∣₂
        (cong ((fst , refl) ∘∙_) (∘∙-assoc axis (π ∘∙ top) u)
          ∙ sym (∘∙-assoc (fst , refl) axis ((π ∘∙ top) ∘∙ u))
          ∙ cong (_∘∙ ((π ∘∙ top) ∘∙ u)) (ΣPathP (refl , sym (rUnit refl)))
          ∙ ΣPathP (refl , sym (rUnit refl)))
import FiveImage as Five
open Five.Coaxis using (D; connected; correction; quotient)
module Projected (σ : S₊∙ 15 →∙ S₊∙ 8) (chart : π'LES.fib σ ≃∙ S₊∙ 7) where
  module O = On σ chart

  projected : S₊∙ 14 →∙ D
  projected = quotient ∘∙ (B.quote-bottom ∘∙ O.sphere)

  private
    module M = Test.Detect D connected projected

    abstract
      vanishes : T.∥ M.Check.Null M.test ∥₁
      vanishes = T.rec T.squash₁
        (λ h → M.Check.Cone.low (fst Cover.spherical-cover) (pt (S₊∙ 11)) M.test h dim11)
        (O.detect M.connected M.height M.y (M.test ∘ fst quotient) M.restriction)

      natural : (a : π' 14 (S₊∙ 14)) →
        fst (π'∘∙Hom 13 quotient) (fst (B.L.A→B 13) (fst (π'∘∙Hom 13 O.sphere) a)) ≡
          fst (π'∘∙Hom 13 projected) a
      natural = ST.elim (λ _ → ST.isSetPathImplicit) λ u → cong ∣_∣₂
        (cong (quotient ∘∙_) (sym (∘∙-assoc B.quote-bottom O.sphere u))
          ∙ sym (∘∙-assoc quotient (B.quote-bottom ∘∙ O.sphere) u))

  abstract
    connected-representative : isConnectedFun 15 (fst projected)
    connected-representative = M.connected-map vanishes

    over-boundary : T.∥ Σ[ b ∈ π' 15 (S₊∙ 8) ] ∣ projected ∣₂ ≡ fst correction b ∥₁
    over-boundary = T.map (λ { (b , e) → b , sym
      (cong (fst (π'∘∙Hom 13 quotient)) (cong (fst (B.L.A→B 13)) e)
        ∙ natural ∣ idfun∙ (S₊∙ 14) ∣₂ ∙ cong ∣_∣₂ (∘∙-idˡ projected)) })
      (O.over-boundary ∣ idfun∙ (S₊∙ 14) ∣₂)

    onto : isSurjective (π'∘∙Hom 13 projected)
    onto = M.onto vanishes

    covers : isSurjective correction
    covers y = T.rec T.squash₁ (λ { (a , p) → T.map (λ { (b , e) → b ,
      cong (fst (π'∘∙Hom 13 quotient)) (cong (fst (B.L.A→B 13)) e) ∙ natural a ∙ p })
      (O.over-boundary a) }) (onto y)

import BS3OctonionicProjection as Oct
open import StemThree.FiniteFamilyBound using (ImageBound)
open import TenthImage using (times-five)

module Octonionic = Projected Oct.projection Oct.pointed-fibre

abstract
  primitive-boundary : T.∥ Σ[ b ∈ π' 15 (S₊∙ 8) ] Five.LastCell.Primitive b ∥₁
  primitive-boundary = T.map (λ { (b , e) → b ,
    T.∣ Octonionic.projected , e , Octonionic.connected-representative ∣₁ })
    Octonionic.over-boundary

  covers : isSurjective Five.Coaxis.correction
  covers = Octonionic.covers

  cover-modulo-boundary : Five.CoverModuloBoundary
  cover-modulo-boundary = Five.Coaxis.cover covers

  estimate : Five.Bottom → ImageBound 3 (times-five 8)
  estimate = Five.Coaxis.estimate covers
