{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Spheres.CarrierCoordinateEvaluation9 where

-- Transport an established whole native readback theorem along a change
-- of SOURCE coordinates. The target incidence type is fixed. The final
-- cochain map is the existing coordinate-change package, including its
-- constant normalization; no selected-point observation is substituted.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Univalence using (EquivJ)
open import Cubical.Data.Nat using (ℕ)
import Cubical.Data.Nat.Order as O
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)
import Hopf.Cochains.BoundedCochains as Core
import Hopf.Cochains.CochainCoordinateChange as Coordinates
import Hopf.Carriers.Evaluation.CarrierExtensionDataEvaluation9 as Reading

module Construction {ℓ : Level}
  (D : Type ℓ) (proper inclusive : D → D → Type ℓ)
  (weaken : {p q : D} → proper p q → inclusive p q)
  (rank : D → ℕ) (X : Type ℓ) (cutoff : ℕ) where

  module Target = Core.Construction D proper inclusive weaken rank
    using (Region; Certificate; Cochain9; const9; res9)
  module Coordinate = Coordinates.Construction D proper inclusive weaken rank
    using (identityChange9; change9; change9Refl; module Pulled)

  module At (A : Type ℓ) (e : A ≃ D) where
    f : A → D
    f = equivFun e

    sourceProper sourceInclusive : A → A → Type ℓ
    sourceProper p q = proper (f p) (f q)
    sourceInclusive p q = inclusive (f p) (f q)
    sourceWeak : {p q : A} → sourceProper p q → sourceInclusive p q
    sourceWeak {p} {q} h = weaken {f p} {f q} h
    sourceRank : A → ℕ
    sourceRank p = rank (f p)

    module Source = Core.Construction A sourceProper sourceInclusive sourceWeak sourceRank
      using (Cochain9; const9)
    module Change = Coordinate.Pulled A e using (Change9; coordinateEquiv; constant)

    changed : Change.Change9 → (U : Target.Region) →
      NormalizedMap (Target.const9 U {X = X}) (Source.const9 (λ p → U (f p)) {X = X})
    changed change U = equivFun (Change.coordinateEquiv change U X) ,
      (λ x → sym (Change.constant change U X x))

    module Carrier
      (ident : (p : A) → sourceInclusive p p)
      (T : A → D → Type ℓ)
      (propT : (p : A) (d : D) → isProp (T p d))
      (inside : (q p : A) → sourceProper q p → (d : D) → T q d → T p d) where

      module R = Reading.Construction A D
        sourceProper sourceInclusive sourceWeak sourceRank ident
        proper inclusive weaken rank T propT inside X
        using (Image; module Solid)

      module Solid (solid : (p : A) → isEquiv (Target.const9 (T p) {X = X})) where
        module Reader = R.Solid solid using (Model9; readPair9)

        Statement : Change.Change9 → Type (ℓ-suc ℓ)
        Statement change = (model : Reader.Model9) (U V : Target.Region)
          (propV : (d : D) → isProp (V d))
          (image : R.Image (λ p → U (f p)) V)
          (inclusion : (d : D) → U d → V d)
          (faces : (p : A) → U (f p) → Target.Certificate (T p) (f p))
          (bound : (d : D) → U d → rank d O.< cutoff) →
          Reader.readPair9 model (λ p → U (f p)) V propV image
          ≡ strictPrecomposeNormalized (Target.const9 V {X = X})
              (Target.res9 {U = U} {V = V} inclusion {X = X})
              (Source.const9 (λ p → U (f p)) {X = X}) (changed change U)

    Law : Change.Change9 → Type (ℓ-suc ℓ)
    Law change =
      (ident : (p : A) → sourceInclusive p p)
      (T : A → D → Type ℓ)
      (propT : (p : A) (d : D) → isProp (T p d))
      (inside : (q p : A) → sourceProper q p → (d : D) → T q d → T p d)
      (solid : (p : A) → isEquiv (Target.const9 (T p) {X = X})) →
      Carrier.Solid.Statement ident T propT inside solid change

  BaseEvaluationData : Type (ℓ-suc ℓ)
  BaseEvaluationData = At.Law D (idEquiv D) Coordinate.identityChange9

  transportEvaluationData : BaseEvaluationData → {A : Type ℓ} (e : A ≃ D) →
    At.Law A e (Coordinate.change9 e)
  transportEvaluationData base = EquivJ
    (λ A e → At.Law A e (Coordinate.change9 e))
    (subst (At.Law D (idEquiv D)) (sym Coordinate.change9Refl) base)
