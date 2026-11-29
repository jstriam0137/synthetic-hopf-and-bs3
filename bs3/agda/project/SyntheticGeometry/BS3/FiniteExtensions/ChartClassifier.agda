{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.FiniteExtensions.ChartClassifier where

-- An actual fundamental-group coordinate produces its classifying map.
-- When the actual two-truncation is a groupoid, this same map induces
-- equivalences of complete map spaces into arbitrary two-types.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels hiding (extend)
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (πGr; πFun; πHom)
open import Cubical.Homotopy.Loopspace using (Ω→)
import Cubical.HITs.EilenbergMacLane1 as EM
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.SetTruncation as ST
import Cubical.Homotopy.EilenbergMacLane.Properties as EMP
import SyntheticGeometry.Cellular.EMRecognition as Recognition
import SyntheticGeometry.Cellular.LowerOrbit.RealizeLoopTransfer as Loop
import SyntheticGeometry.Cellular.LowerOrbit.CharacterRealization as R
open import SyntheticGeometry.Cellular.LowerOrbit.CharacterPushout using (pi-comp)

private
  variable ℓX ℓY ℓZ ℓG ℓH : Level

BG : Group ℓG → Pointed ℓG
BG G = EM.EM₁ G , EM.embase

embedding : (G : Group ℓG) → GroupIso G (πGr 0 (BG G))
embedding G = compGroupIso
  (invIso (EMP.ΩEM₁Iso G) , makeIsGroupHom (EM.emloop-comp G))
  (R.raw-iso (BG G) EM.emsquash)

one-type-map : {X : Pointed ℓX} {Y : Pointed ℓY}
  → isConnected 2 (typ X) → isConnected 2 (typ Y)
  → isGroupoid (typ X) → isGroupoid (typ Y)
  → (f : X →∙ Y) → isEquiv (πFun 0 f) → isEquiv (f .fst)
one-type-map {X = X} {Y = Y} cx cy tx ty f ef =
  Recognition.connected-loop-detection (pt X) (f .fst) cx cy unbased
  where
  based : isEquiv (Ω→ f .fst)
  based = compEquiv (isoToEquiv (R.raw-iso X tx .fst))
    (compEquiv (πFun 0 f , ef) (isoToEquiv (invIso (R.raw-iso Y ty .fst)))) .snd
  conjugation = conjugatePathEquiv (f .snd)
  composite : isEquiv (λ p → conjugation .fst (cong (f .fst) p))
  composite = subst isEquiv
    (funExt (λ p → doubleCompPath-elim' (sym (f .snd)) (cong (f .fst) p) (f .snd))) based
  unbased : isEquiv (cong (f .fst) :> ((pt X ≡ pt X) → (f .fst (pt X) ≡ f .fst (pt X))))
  unbased = lCancelIsEquiv (conjugation .fst) (cong (f .fst)) composite (conjugation .snd)

truncation-pi-equiv : (X : Pointed ℓX)
  → isEquiv (πFun 0 ((Tr.∣_∣ {n = 2}) , refl) :> (πGr 0 X .fst → _))
truncation-pi-equiv X = subst isEquiv (sym (funExt comparison))
  (isoToEquiv (compGroupIso (R.truncation-loop-iso X)
    (R.raw-iso (Tr.hLevelTrunc∙ 3 X) (Tr.isOfHLevelTrunc 3)) .fst) .snd)
  where
  comparison : (p : πGr 0 X .fst)
    → πFun 0 ((Tr.∣_∣ {n = 2}) , refl) p
      ≡ ST.∣ Iso.fun (R.truncation-loop-iso X .fst) p ∣₂
  comparison = ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _))
    (λ p → cong ST.∣_∣₂ (sym (rUnit (cong (Tr.∣_∣ {n = 2}) p))))

module Classifier (X : Pointed ℓX) (connected : isConnected 2 (typ X))
  {G : Group ℓG} (chart : GroupIso (πGr 0 X) G) where
  private
    character = compGroupHom (GroupIso→GroupHom chart) (GroupIso→GroupHom (embedding G))
    realized = R.realize X (BG G) connected EM.emsquash character

  classify : X →∙ BG G
  classify = realized .fst
  action : (p : πGr 0 X .fst)
    → πFun 0 classify p ≡ Iso.fun (embedding G .fst) (Iso.fun (chart .fst) p)
  action = realized .snd

  private
    X₁ = Tr.hLevelTrunc∙ 3 X
    connected₁ : isConnected 2 (typ X₁)
    connected₁ = isOfHLevelRetractFromIso 0 (invIso (Tr.truncOfTruncIso 2 1)) connected
    unit : X →∙ X₁
    unit = Tr.∣_∣ , refl
    lowered : X₁ →∙ BG G
    lowered = Tr.rec EM.emsquash (classify .fst) , classify .snd
    composite-path : lowered ∘∙ unit ≡ classify
    composite-path = ΣPathP (refl , sym (lUnit (classify .snd)))
    combined : (p : πGr 0 X .fst)
      → πFun 0 lowered (πFun 0 unit p)
        ≡ Iso.fun (embedding G .fst) (Iso.fun (chart .fst) p)
    combined p = sym (pi-comp unit lowered p)
      ∙ cong (λ f → πFun 0 f p) composite-path ∙ action p
    combined-equiv : isEquiv (λ p → πFun 0 lowered (πFun 0 unit p))
    combined-equiv = subst isEquiv (sym (funExt combined))
      (isoToEquiv (compGroupIso chart (embedding G) .fst) .snd)
    lowered-pi-equiv : isEquiv (πFun 0 lowered)
    lowered-pi-equiv = rCancelIsEquiv (πFun 0 lowered) (πFun 0 unit)
      combined-equiv (truncation-pi-equiv X)

  one-type-equivalence : typ X₁ ≃ EM.EM₁ G
  one-type-equivalence = lowered .fst ,
    one-type-map connected₁ (EMP.isConnectedEM₁ G) (Tr.isOfHLevelTrunc 3)
      EM.emsquash lowered lowered-pi-equiv

  module Classes (two-type-groupoid : isGroupoid (Tr.∥ typ X ∥ 4))
    (Z : Type ℓZ) (level-Z : isOfHLevel 4 Z) where
    private
      raise : typ X₁ → Tr.∥ typ X ∥ 4
      raise = Tr.rec two-type-groupoid Tr.∣_∣
      extend : (typ X → Z) → Tr.∥ typ X ∥ 4 → Z
      extend = Tr.rec level-Z

    restrict : (EM.EM₁ G → Z) → typ X → Z
    restrict f x = f (classify .fst x)
    inverse : (typ X → Z) → EM.EM₁ G → Z
    inverse f b = extend f (raise (invEq one-type-equivalence b))

    private
      on-one-type : (f : EM.EM₁ G → Z) (x : typ X₁)
        → extend (restrict f) (raise x) ≡ f (one-type-equivalence .fst x)
      on-one-type f = Tr.elim (λ _ → level-Z _ _) (λ _ → refl)

    restrict-inverse : (f : typ X → Z) → restrict (inverse f) ≡ f
    restrict-inverse f = funExt (λ x → cong (λ t → extend f (raise t))
      (retEq one-type-equivalence Tr.∣ x ∣))
    inverse-restrict : (f : EM.EM₁ G → Z) → inverse (restrict f) ≡ f
    inverse-restrict f = funExt (λ b → on-one-type f (invEq one-type-equivalence b)
      ∙ cong f (secEq one-type-equivalence b))

    maps-iso : Iso (EM.EM₁ G → Z) (typ X → Z)
    maps-iso = iso restrict inverse restrict-inverse inverse-restrict
    maps : (EM.EM₁ G → Z) ≃ (typ X → Z)
    maps = isoToEquiv maps-iso
    components : ST.∥ (EM.EM₁ G → Z) ∥₂ ≃ ST.∥ (typ X → Z) ∥₂
    components = isoToEquiv (ST.setTruncIso maps-iso)

bmap : {G : Group ℓG} {H : Group ℓH} → GroupHom G H → BG G →∙ BG H
bmap h = EMP.inducedFun-EM₁ h , refl

bloop-pi : {G : Group ℓG} {H : Group ℓH} (h : GroupHom G H) (g : G .fst)
  → πFun 0 (bmap h) (Iso.fun (embedding G .fst) g)
    ≡ Iso.fun (embedding H .fst) (h .fst g)
bloop-pi h g = cong ST.∣_∣₂ (sym (rUnit (EM.emloop (h .fst g))))

natural : {X : Pointed ℓX} {Y : Pointed ℓY}
  (cx : isConnected 2 (typ X)) (cy : isConnected 2 (typ Y))
  {G : Group ℓG} {H : Group ℓH}
  (ex : GroupIso (πGr 0 X) G) (ey : GroupIso (πGr 0 Y) H)
  (f : X →∙ Y) (h : GroupHom G H)
  (square : (p : πGr 0 X .fst) → Iso.fun (ey .fst) (πFun 0 f p) ≡ h .fst (Iso.fun (ex .fst) p))
  (x : typ X) → Classifier.classify Y cy ey .fst (f .fst x)
    ≡ bmap h .fst (Classifier.classify X cx ex .fst x)
natural {X = X} {Y = Y} cx cy {G} {H} ex ey f h square =
  R.equal-maps cx EM.emsquash (CY.classify ∘∙ f) (bmap h ∘∙ CX.classify)
    (λ p → pi-comp f CY.classify p ∙ CY.action (πFun 0 f p)
      ∙ cong (Iso.fun (embedding H .fst)) (square p)
      ∙ sym (bloop-pi h (Iso.fun (ex .fst) p))
      ∙ cong (πFun 0 (bmap h)) (sym (CX.action p))
      ∙ sym (pi-comp CX.classify (bmap h) p))
  where
  module CX = Classifier X cx ex
  module CY = Classifier Y cy ey
