{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.ProjectiveApproximation where

-- The suspension unit on the two-sphere determines a map from ΩS³ to
-- the circle classifying space by Freudenthal. On domains of dimension
-- at most eight we can lift it to CP⁴, retaining the prescribed line.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (toSusp)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
import SyntheticGeometry.Cellular.HomotopyDimension as Dim
open import TorusSmallRestriction using (BT)
open import StemSeven.ProjectiveExtension using (module CP; L; line; total)

bottom : CP.HP 1 → CP.HP 4
bottom z = CP.inclusion 3 (CP.inclusion 2 (CP.inclusion 1 z))

private
  σ = toSusp (S₊∙ 2)
  start = bottom ∘ invEq line
  into = CP.classifier 4 ∘ start
  liftIso : Iso (L → typ BT) (S₊ 2 → typ BT)
  liftIso = elim.isIsoPrecompose σ 4 (λ _ → typ BT , Tr.isOfHLevelTrunc 4)
    (isConnectedσ 1 (sphereConnected 2))

abstract
  classifying : L → typ BT
  classifying = Iso.inv liftIso into

  on-unit : (x : S₊ 2) → classifying (σ x) ≡ into x
  on-unit = funExt⁻ (Iso.sec liftIso into)

  connected : (b : typ BT) → isConnected 10 (CP.coordinates 4 b)
  connected b = Tr.rec isPropIsContr
    (λ p → subst (λ t → isConnected 10 (CP.coordinates 4 t)) p based)
    (fst (isConnectedPath 1 (isConnectedSubtr 2 1 (isConnectedEM {G' = ℤAbGroup} 2)) (pt BT) b))
    where
    based : isConnected 10 (CP.coordinates 4 (pt BT))
    based = isConnectedRetractFromIso 10 (equivToIso
      (compEquiv (invEquiv (CP.total-coordinates 4)) (total 4))) (sphereConnected 9)

Result : {X : Type₀} → (S₊ 2 → X) → Type₀
Result {X} i = Σ[ g ∈ (X → CP.HP 4) ] ((x : S₊ 2) → g (i x) ≡ start x)

abstract
  approximate : {X : Type₀} → Dim.Dimension ℓ-zero 8 X → (i : S₊ 2 → X) →
    (f : X → typ BT) → ((x : S₊ 2) → f (i x) ≡ into x) → PT.∥ Result i ∥₁
  approximate {X} dim i f p = PT.rec PT.squash₁ build
    (dim (CP.coordinates 4 ∘ f) (λ x → isConnectedSubtr 9 1 (connected (f x))))
    where
    build : (s : (x : X) → CP.coordinates 4 (f x)) → PT.∥ Result i ∥₁
    build s = PT.map (λ h → (λ x → f x , s x) , λ x → ΣPathP (p x , h x))
      (Dim.sphere 2 (λ x → PathP (λ t → CP.coordinates 4 (p x t)) (s (i x)) (snd (start x)))
        (λ x → isConnectedPathP 3 (isConnectedSubtr 4 6 (connected (into x))) _ _))

  lift : {X : Type₀} → Dim.Dimension ℓ-zero 8 X → (i : S₊ 2 → X) →
    (f : X → L) → ((x : S₊ 2) → f (i x) ≡ toSusp (S₊∙ 2) x) → PT.∥ Result i ∥₁
  lift dim i f p = approximate dim i (classifying ∘ f)
    (λ x → cong classifying (p x) ∙ on-unit x)
