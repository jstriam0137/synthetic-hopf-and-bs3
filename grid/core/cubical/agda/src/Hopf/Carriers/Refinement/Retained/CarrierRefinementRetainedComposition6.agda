{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Refinement.Retained.CarrierRefinementRetainedComposition6 where

-- Typed constructor caches for the actual structural data-map laws.
-- Identity is the ordinary fibrant inductive equality, not SSet or a
-- rewrite rule. These declarations must themselves be kernel checked.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ)
import Hopf.Foundations.InductiveIdentity as Id
import Hopf.Carriers.Induction.CarrierRefinementRetained6 as Retained
import Hopf.Carriers.Refinement.Retained.CarrierRefinementRetainedIdentity6 as Cached

module Construction {ℓ : Level}
  (C D : Type ℓ)
  (pr le : C → C → Type ℓ)
  (weak : {p q : C} → pr p q → le p q)
  (rank : C → ℕ) (ident : (p : C) → le p p)
  (tf tl : D → D → Type ℓ)
  (tw : {p q : D} → tf p q → tl p q) (dim : D → ℕ)
  (T K : C → D → Type ℓ)
  (propT : (p : C) (d : D) → isProp (T p d))
  (propK : (p : C) (d : D) → isProp (K p d))
  (insideT : (q p : C) → pr q p → (d : D) → T q d → T p d)
  (insideK : (q p : C) → pr q p → (d : D) → K q d → K p d)
  (j : (p : C) (d : D) → T p d → K p d)
  (X : Type ℓ) where

  module B = Retained.Construction C D pr le weak rank ident tf tl tw dim
    T K propT propK insideT insideK j X
    using (module SP; module LP; module Target; module Solid)
  module SP = B.SP using (Region; Ambient; Inc; Include)
  module LP = B.LP using (TotalProgram6; mapTotal6; restrictTotal6)
  module Target = B.Target using (const9)

  module Solid (solidK : (p : C) → isEquiv (Target.const9 (K p) {X = X})) where
    module Cache = Cached.Construction.Solid C D pr le weak rank ident tf tl tw dim
      T K propT propK insideT insideK j X solidK using (module Ambient; module Restriction)
    module P = B.Solid solidK using (ProgramFillers6; WholeFillers6; sourceFillers6; normalizeProgramFillers6;
      restrictFillers6; restrictProgramFillers6; preFillers6; preProgramFillers6)

    module Composition (U : SP.Region) (V W Z : SP.Ambient)
      (first : SP.Inc V W) (second : SP.Inc W Z) (pair : LP.TotalProgram6 U V) where
      combined : SP.Inc V Z
      combined d v = second d (first d v)
      middle = LP.mapTotal6 {U = U} {V = V} {W = W} first pair
      final = LP.mapTotal6 {U = U} {V = V} {W = Z} combined pair

      program : (fillers : P.ProgramFillers6 U V pair) →
        Id.Identity {A = P.ProgramFillers6 U Z final}
          (P.preProgramFillers6 U W Z second middle (P.preProgramFillers6 U V W first pair fillers))
          (P.preProgramFillers6 U V Z combined pair fillers)
      program fillers = Id.identity {A = P.ProgramFillers6 U Z final}
        {x = P.preProgramFillers6 U V Z combined pair fillers}

      normalized : (fillers : P.WholeFillers6 U V pair) →
        Id.Identity {A = P.WholeFillers6 U Z final}
          (P.preFillers6 U W Z second middle (P.preFillers6 U V W first pair fillers))
          (P.preFillers6 U V Z combined pair fillers)
      normalized fillers = Id.identity {A = P.WholeFillers6 U Z final}
        {x = P.preFillers6 U V Z combined pair fillers}

      module Comparison (fillers : P.ProgramFillers6 U V pair)
        (path : P.sourceFillers6 U V pair ≡ P.normalizeProgramFillers6 U V pair fillers) where
        firstComparison = Cache.Ambient.comparison U W Z second middle
          (P.preProgramFillers6 U V W first pair fillers)
          (Cache.Ambient.comparison U V W first pair fillers path)
        lastComparison = Cache.Ambient.comparison U V Z combined pair fillers path
        Space = P.sourceFillers6 U Z final ≡ P.normalizeProgramFillers6 U Z final
          (P.preProgramFillers6 U V Z combined pair fillers)
        square : Path Space firstComparison lastComparison
        square j i = Id.identityToPath (normalized (path i)) j
        lineIdentity : (j : I) → Id.Identity {A = Space} (square j) lastComparison
        lineIdentity j = Id.identity {A = Space} {x = lastComparison}
        certificate : Id.Identity {A = Space} firstComparison lastComparison
        certificate = lineIdentity i0
      open Comparison public using () renaming (certificate to comparison)

    module SourceAmbient {U V : SP.Region} (W Z : SP.Ambient)
      (source : SP.Include U V) (ambient : SP.Inc W Z) (pair : LP.TotalProgram6 V W) where
      restricted = LP.restrictTotal6 {U = U} {V = V} {W = W} source pair
      mapped = LP.mapTotal6 {U = V} {V = W} {W = Z} ambient pair
      final = LP.restrictTotal6 {U = U} {V = V} {W = Z} source mapped

      program : (fillers : P.ProgramFillers6 V W pair) →
        Id.Identity {A = P.ProgramFillers6 U Z final}
          (P.preProgramFillers6 U W Z ambient restricted
            (P.restrictProgramFillers6 {U = U} {V = V} {W = W} source pair fillers))
          (P.restrictProgramFillers6 {U = U} {V = V} {W = Z} source mapped
            (P.preProgramFillers6 V W Z ambient pair fillers))
      program fillers = Id.identity {A = P.ProgramFillers6 U Z final}
        {x = P.restrictProgramFillers6 {U = U} {V = V} {W = Z} source mapped
          (P.preProgramFillers6 V W Z ambient pair fillers)}

      normalized : (fillers : P.WholeFillers6 V W pair) →
        Id.Identity {A = P.WholeFillers6 U Z final}
          (P.preFillers6 U W Z ambient restricted
            (P.restrictFillers6 {U = U} {V = V} {W = W} source pair fillers))
          (P.restrictFillers6 {U = U} {V = V} {W = Z} source mapped
            (P.preFillers6 V W Z ambient pair fillers))
      normalized fillers = Id.identity {A = P.WholeFillers6 U Z final}
        {x = P.restrictFillers6 {U = U} {V = V} {W = Z} source mapped
          (P.preFillers6 V W Z ambient pair fillers)}

      module Comparison (fillers : P.ProgramFillers6 V W pair)
        (path : P.sourceFillers6 V W pair ≡ P.normalizeProgramFillers6 V W pair fillers) where
        firstComparison = Cache.Ambient.comparison U W Z ambient restricted
          (P.restrictProgramFillers6 {U = U} {V = V} {W = W} source pair fillers)
          (Cache.Restriction.comparison {U = U} {V = V} {W = W} source pair fillers path)
        lastComparison = Cache.Restriction.comparison {U = U} {V = V} {W = Z} source mapped
          (P.preProgramFillers6 V W Z ambient pair fillers)
          (Cache.Ambient.comparison V W Z ambient pair fillers path)
        Space = P.sourceFillers6 U Z final ≡ P.normalizeProgramFillers6 U Z final
          (P.restrictProgramFillers6 {U = U} {V = V} {W = Z} source mapped
            (P.preProgramFillers6 V W Z ambient pair fillers))
        square : Path Space firstComparison lastComparison
        square j i = Id.identityToPath (normalized (path i)) j
        lineIdentity : (j : I) → Id.Identity {A = Space} (square j) lastComparison
        lineIdentity j = Id.identity {A = Space} {x = lastComparison}
        certificate : Id.Identity {A = Space} firstComparison lastComparison
        certificate = lineIdentity i0
      open Comparison public using () renaming (certificate to comparison)
