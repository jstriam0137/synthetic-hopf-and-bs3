{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Boundary.Restriction.Precompose8 where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Foundations.NormalizedSourceComposition using (postcomposeNormalized)
import Hopf.Carriers.Induction.CarrierRestrictionData8 as Programs
import Hopf.Carriers.Canonical.Tower.CanonicalExtensionData8 as Environment
import Hopf.Carriers.Boundary.Evaluation.NamedOperatorSquare as Named
import Hopf.Carriers.Boundary.Evaluation.PureUnit8 as PureUnit

module Construction {ℓ : Level} (Cell : Type ℓ)
  (proper inclusive : Cell → Cell → Type ℓ)
  (weaken : {p q : Cell} → proper p q → inclusive p q)
  (rank : Cell → ℕ) (ident : (p : Cell) → inclusive p p)
  (T : Cell → Cell → Type ℓ) (propT : (p q : Cell) → isProp (T p q))
  (inside : (q p : Cell) → proper q p → (d : Cell) → T q d → T p d)
  (X : Type ℓ) where
  module E = Environment.Construction Cell proper inclusive weaken rank ident T propT inside X
    using (module S; module Solid; Selection)
  module S = E.S
  module P = Programs.Construction Cell Cell proper inclusive weaken rank ident T propT inside
    using (TotalProgram8; lowerProgram8)

  module Solid (solid : (p : Cell) → isEquiv (S.const9 (T p) {X = X})) where
    module F = E.Solid solid using (module C; module At; module Lower)
    module C = F.C
    module Lower = F.Lower

    module At (U V : S.Region) (pair : P.TotalProgram8 U V) (faces : E.Selection U)
      (p : Cell) (r : rank p ≡ 7) (u : S.Certificate U p) where
      module Local = F.At U faces p u using (localProjection; localCanonicalization; localTail; nativeBoundaryComparison)
      module Arg = PureUnit.Construction.Solid.At Cell proper inclusive weaken rank ident T propT inside X
        solid U V pair p r u using (localArgument; unitIdentity)
      module Sq = Named.Construction (S.const9 V {X = X}) Arg.localArgument (S.const7 (S.Below p) {X = X})
      kit : Sq.Interface (C.LocalDomain7.unit p)
      kit = Sq.named (C.LocalDomain7.unit p) Arg.unitIdentity
      transform = Sq.Interface.transform kit

      LeftEnd = postcomposeNormalized (S.const9 V {X = X}) (S.const7 U {X = X})
        (S.res7 {U = S.Below p} {V = U} (S.includeFaces {U = U} {p = p} u) {X = X})
        (Lower.reader U V (fst pair , P.lowerProgram8 (snd pair)) faces)
      TargetEnd = Lower.restriction (S.Below p) V
        (λ q h → fst pair p (u p (ident p)) q (faces p (u p (ident p)) q (weaken h)))

      projection : NormalizedMap (S.const9 V {X = X}) (S.const7 (S.Below p) {X = X})
      projection = transform Local.localProjection

      first : LeftEnd ≡ projection
      first = cong transform Local.localCanonicalization

      local : projection ≡ TargetEnd
      local = cong transform Local.localTail

      base : LeftEnd ≡ TargetEnd
      base = cong transform Local.nativeBoundaryComparison
