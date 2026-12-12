{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TensorLift where

open import Cubical.Foundations.Prelude hiding (Lift)
open import Cubical.Foundations.Pointed using (typ)
open import Cubical.Foundations.Equiv using (fiber; invEq; invEquiv; compEquiv)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_; +-suc)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊)
open import Cubical.HITs.Sn.Multiplication using (joinSphereEquiv∙)
open import Cubical.Homotopy.Connected
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Truncation as T
import SyntheticGeometry.BS3.Polar.JoinMaps as J
import SyntheticGeometry.Cellular.HomotopyDimension as D
import MixedProjectiveMapDimension as Dim
import SmallProjectiveDesuspension as Stage
open import MixedProjectiveMapTensor using (sum)
open import TorusSmallRestriction using (BT)
open import TensorCoordinates public

M = X × X × S₊ 2
Bottom = S₊ 2 × S₊ 2 × S₊ 2

line : S₊ 2 → X
line z = CP.inclusion 2 (CP.inclusion 1 (invEq Stage.line z))

axes : Bottom → M
axes (x , y , z) = line x , line y , z

tensor : M → typ BT
tensor (x , y , z) = sum (CP.classifier 3 x) (sum (CP.classifier 3 y) (CP.classifier 3 (line z)))

Lift : Type₀
Lift = Σ[ k ∈ (M → CP.HP 7) ] ((m : M) → CP.classifier 7 (k m) ≡ tensor m)

module _ where
  -- Section connectivity as in MixedProjectiveMapDimension, with
  -- the dimension of the factor kept explicit.
  sections : (n : ℕ) {Y : Type₀} → D.Dimension ℓ-zero n Y → (k : ℕ) (F : Y → Type₀) →
    ((x : Y) → isConnected (k + n) (F x)) → isConnected k ((x : Y) → F x)
  sections n {Y} dim zero F c = isConnectedZero ((x : Y) → F x)
  sections n {Y} dim (suc k) F c = PT.rec isPropIsContr build
    (dim F (λ x → isConnectedSubtr (suc n) k
      (subst (λ j → isConnected j (F x)) (sym (+-suc k n)) (c x))))
    where
    build : ((x : Y) → F x) → _
    build h = T.∣ h ∣ₕ , T.elim (λ _ → isOfHLevelPath (suc k) (T.isOfHLevelTrunc _) _ _)
      (λ j → Iso.inv (T.PathIdTruncIso k) (fst (isConnectedRetract k funExt⁻ funExt (λ _ → refl)
        (sections n dim k (λ x → h x ≡ j x)
          (λ x → isConnectedPath (k + n) (c x) (h x) (j x))))))

private
  j₃ = compEquiv (J.map-equiv Stage.circle Stage.circle) (fst (joinSphereEquiv∙ 1 1))
  j₅ = compEquiv (J.map-equiv j₃ Stage.circle) (fst (joinSphereEquiv∙ 3 1))

  plane : D.Dimension ℓ-zero 4 (CP.HP 2)
  plane = D.along-equiv (invEquiv (CP.Successor.successor 1))
    (D.pushout 3 (CP.projection 1) (λ _ → tt)
      (D.along-equiv (invEquiv (compEquiv (CP.total-coordinates 1) j₃)) (D.sphere 3))
      (D.weaken (D.weaken (D.along-equiv (invEquiv Stage.line) (D.sphere 2))))
      (D.weaken (D.weaken (D.weaken (D.weaken D.unit)))))

  space : D.Dimension ℓ-zero 6 X
  space = D.along-equiv (invEquiv (CP.Successor.successor 2))
    (D.pushout 5 (CP.projection 2) (λ _ → tt)
      (D.along-equiv (invEquiv (compEquiv (CP.total-coordinates 2) j₅)) (D.sphere 5))
      (D.weaken (D.weaken plane))
      (D.weaken (D.weaken (D.weaken (D.weaken (D.weaken (D.weaken D.unit)))))))

abstract
  product : D.Dimension ℓ-zero 14 M
  product F c = PT.map (λ h m → h (fst m) (snd m))
    (space (λ x → (b : X × S₊ 2) → F (x , b))
      (λ x → sections 8 (Dim.At.product ℓ-zero) 7 (λ b → F (x , b)) (λ b → c (x , b))))

  lift-exists : PT.∥ Lift ∥₁
  lift-exists = PT.map (λ h → (λ m → fst (h m)) , λ m → snd (h m))
    (product (λ m → fiber (CP.classifier 7) (tensor m))
      (λ m → isConnectedFunSubtr 15 1 (CP.classifier 7) (connected 7) (tensor m)))
