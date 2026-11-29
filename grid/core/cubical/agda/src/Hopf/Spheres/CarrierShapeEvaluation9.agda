{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Spheres.CarrierShapeEvaluation9 where

-- An ordinary path of source incidence structures transports a complete
-- readback theorem for every relevant carrier-reader model. The target
-- cells and their cochains stay fixed; the output is changed by the
-- existing whole-cochain shape package and its normalization.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ)
import Cubical.Data.Nat.Order as O
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Foundations.NormalizedComposition using (composeNormalized)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)
open import Hopf.Foundations.NormalizedStrictComposition using (postcomposeAsComposition)
import Hopf.Cochains.BoundedCochains as Core
import Hopf.Cochains.CochainShapeChange9 as Shapes
import Hopf.Carriers.Evaluation.CarrierExtensionDataEvaluation9 as Reading

module Construction {ℓ : Level}
  (C D : Type ℓ)
  (targetProper targetInclusive : D → D → Type ℓ)
  (targetWeaken : {p q : D} → targetProper p q → targetInclusive p q)
  (targetRank : D → ℕ) (selected : C → D) (X : Type ℓ) (cutoff : ℕ) where

  module Target = Core.Construction D targetProper targetInclusive targetWeaken targetRank
    using (Region; Certificate; Cochain9; const9; res9)
  module Shape = Shapes.Construction C
    using (Shape; proper; inclusive; weaken; rank; Change9; identity; change; changeRefl; module Between)

  module At (shape : Shape.Shape) where
    sourceProper sourceInclusive : C → C → Type ℓ
    sourceProper p q = fst (Shape.proper shape p q)
    sourceInclusive p q = fst (Shape.inclusive shape p q)
    sourceWeak : {p q : C} → sourceProper p q → sourceInclusive p q
    sourceWeak {p} {q} h = Shape.weaken shape p q h
    sourceRank : C → ℕ
    sourceRank = Shape.rank shape

    module Source = Core.Construction C sourceProper sourceInclusive sourceWeak sourceRank
      using (Cochain9; const9)

    Reference : Type (ℓ-suc ℓ)
    Reference = (U : Target.Region) → NormalizedMap (Target.const9 U {X = X})
      (Source.const9 (λ p → U (selected p)) {X = X})

    module Carrier
      (ident : (p : C) → sourceInclusive p p)
      (T : C → D → Type ℓ)
      (propT : (p : C) (d : D) → isProp (T p d))
      (inside : (q p : C) → sourceProper q p → (d : D) → T q d → T p d) where

      module R = Reading.Construction C D
        sourceProper sourceInclusive sourceWeak sourceRank ident
        targetProper targetInclusive targetWeaken targetRank T propT inside X
        using (Image; module Solid)

      module Solid (solid : (p : C) → isEquiv (Target.const9 (T p) {X = X})) where
        module Reader = R.Solid solid using (Model9; readPair9)

        Statement : Reference → Type (ℓ-suc ℓ)
        Statement reference = (model : Reader.Model9) (U V : Target.Region)
          (propV : (d : D) → isProp (V d))
          (image : R.Image (λ p → U (selected p)) V)
          (inclusion : (d : D) → U d → V d)
          (faces : (p : C) → U (selected p) → Target.Certificate (T p) (selected p))
          (bound : (d : D) → U d → targetRank d O.< cutoff) →
          Reader.readPair9 model (λ p → U (selected p)) V propV image
          ≡ strictPrecomposeNormalized (Target.const9 V {X = X})
              (Target.res9 {U = U} {V = V} inclusion {X = X})
              (Source.const9 (λ p → U (selected p)) {X = X}) (reference U)

    Law : Reference → Type (ℓ-suc ℓ)
    Law reference =
      (ident : (p : C) → sourceInclusive p p)
      (T : C → D → Type ℓ)
      (propT : (p : C) (d : D) → isProp (T p d))
      (inside : (q p : C) → sourceProper q p → (d : D) → T q d → T p d)
      (solid : (p : C) → isEquiv (Target.const9 (T p) {X = X})) →
      Carrier.Solid.Statement ident T propT inside solid reference

  shapePair : {before after : Shape.Shape} → Shape.Change9 before after →
    (U : Target.Region) →
    NormalizedMap (At.Source.const9 before (λ p → U (selected p)) {X = X})
      (At.Source.const9 after (λ p → U (selected p)) {X = X})
  shapePair {before} {after} change U =
    equivFun (Shape.Between.cochainEquiv {before = before} {after = after} change (λ p → U (selected p)) X) ,
    (λ x → sym (Shape.Between.constant {before = before} {after = after} change (λ p → U (selected p)) X x))

  postBy : {before after : Shape.Shape} → Shape.Change9 before after →
    At.Reference before → At.Reference after
  postBy {before} {after} change reference U = composeNormalized
    (Target.const9 U {X = X})
    (At.Source.const9 before (λ p → U (selected p)) {X = X})
    (At.Source.const9 after (λ p → U (selected p)) {X = X})
    (reference U) (shapePair change U)

  postReference : {before after : Shape.Shape} → before ≡ after →
    At.Reference before → At.Reference after
  postReference path = postBy (Shape.change path)

  referenceIdentity : (before : Shape.Shape) (reference : At.Reference before) →
    reference ≡ postReference {before = before} refl reference
  referenceIdentity before reference =
    funExt (λ U → postcomposeAsComposition (Target.const9 U {X = X})
      (At.Source.const9 before (λ p → U (selected p)) {X = X})
      (λ s → s) (reference U))
    ∙ cong (λ change → postBy {before = before} {after = before} change reference)
        (sym (Shape.changeRefl before))

  transportEvaluationData : {before after : Shape.Shape}
    (reference : At.Reference before) → At.Law before reference →
    (path : before ≡ after) → At.Law after (postReference path reference)
  transportEvaluationData {before} reference base = J
    (λ after path → At.Law after (postReference path reference))
    (subst (At.Law before) (referenceIdentity before reference) base)
