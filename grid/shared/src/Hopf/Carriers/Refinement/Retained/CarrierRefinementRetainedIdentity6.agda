{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Refinement.Retained.CarrierRefinementRetainedIdentity6 where

-- Reuse checked constant-body Path laws through ordinary fibrant
-- constructor certificates. The constructor is checked at a fresh
-- interval; evaluation at an endpoint gives the cached equality.
-- No arbitrary conversion from Path to a judgmental equality is used.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ)
import Hopf.Foundations.InductiveIdentity as Id
import Hopf.Carriers.Induction.CarrierRefinementRetained6 as Retained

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
    module P = B.Solid solidK using (ProgramFillers6; WholeFillers6; sourceFillers6;
      normalizeProgramFillers6; restrictFillers6; restrictProgramFillers6;
      preFillers6; preProgramFillers6; module NormalizeAmbient; sourceAmbient6; normalizeAmbient6;
      sourceRestriction6; normalizeRestriction6)

    module Ambient (U : SP.Region) (V W : SP.Ambient)
      (inclusion : SP.Inc V W) (pair : LP.TotalProgram6 U V) where
      mappedPair = LP.mapTotal6 {U = U} {V = V} {W = W} inclusion pair
      F = P.WholeFillers6 U W mappedPair
      first = P.preFillers6 U V W inclusion pair (P.sourceFillers6 U V pair)
      last = P.sourceFillers6 U W mappedPair
      sourceLine : (i : I) → Id.Identity {A = F}
        (P.sourceAmbient6 U V W inclusion pair i) first
      sourceLine i = Id.identity {A = F} {x = first}
      source : Id.Identity {A = F} first last
      source = Id.reverse (sourceLine i1)

      anyComparison : (value : P.WholeFillers6 U V pair) →
        P.sourceFillers6 U V pair ≡ value → last ≡ P.preFillers6 U V W inclusion pair value
      anyComparison value path = Id.castPath {A = F} {a = first} {a' = last}
        {b = P.preFillers6 U V W inclusion pair value} {b' = P.preFillers6 U V W inclusion pair value}
        source Id.identity (cong (P.preFillers6 U V W inclusion pair) path)

      module Normalize (fillers : P.ProgramFillers6 U V pair) where
        firstNormal = P.preFillers6 U V W inclusion pair
          (P.normalizeProgramFillers6 U V pair fillers)
        lastNormal = P.normalizeProgramFillers6 U W mappedPair
          (P.preProgramFillers6 U V W inclusion pair fillers)
        normal : Id.Identity {A = F} firstNormal lastNormal
        normal = P.NormalizeAmbient.certificate U V W inclusion pair fillers
      open Normalize public using (normal)

      comparison : (fillers : P.ProgramFillers6 U V pair) →
        P.sourceFillers6 U V pair ≡ P.normalizeProgramFillers6 U V pair fillers →
        last ≡ Normalize.lastNormal fillers
      comparison fillers path = Id.castPath {A = F}
        {a = first} {a' = last}
        {b = Normalize.firstNormal fillers} {b' = Normalize.lastNormal fillers}
        source (normal fillers) (cong (P.preFillers6 U V W inclusion pair) path)


    module Restriction {U V : SP.Region} {W : SP.Ambient}
      (inclusion : SP.Include U V) (pair : LP.TotalProgram6 V W) where
      restrictedPair = LP.restrictTotal6 {U = U} {V = V} {W = W} inclusion pair
      F = P.WholeFillers6 U W restrictedPair
      first = P.restrictFillers6 {U = U} {V = V} {W = W} inclusion pair (P.sourceFillers6 V W pair)
      last = P.sourceFillers6 U W restrictedPair
      sourceLine : (i : I) → Id.Identity {A = F}
        (P.sourceRestriction6 {U = U} {V = V} {W = W} inclusion pair i) first
      sourceLine i = Id.identity {A = F} {x = first}
      source : Id.Identity {A = F} first last
      source = Id.reverse (sourceLine i1)

      anyComparison : (value : P.WholeFillers6 V W pair) →
        P.sourceFillers6 V W pair ≡ value →
        last ≡ P.restrictFillers6 {U = U} {V = V} {W = W} inclusion pair value
      anyComparison value path = Id.castPath {A = F} {a = first} {a' = last}
        {b = P.restrictFillers6 {U = U} {V = V} {W = W} inclusion pair value}
        {b' = P.restrictFillers6 {U = U} {V = V} {W = W} inclusion pair value}
        source Id.identity (cong (P.restrictFillers6 {U = U} {V = V} {W = W} inclusion pair) path)

      module Normalize (fillers : P.ProgramFillers6 V W pair) where
        firstNormal = P.restrictFillers6 {U = U} {V = V} {W = W} inclusion pair
          (P.normalizeProgramFillers6 V W pair fillers)
        lastNormal = P.normalizeProgramFillers6 U W restrictedPair
          (P.restrictProgramFillers6 {U = U} {V = V} {W = W} inclusion pair fillers)
        normalLine : (i : I) → Id.Identity {A = F}
          (P.normalizeRestriction6 {U = U} {V = V} {W = W} inclusion pair fillers i) firstNormal
        normalLine i = Id.identity {A = F} {x = firstNormal}
        normal : Id.Identity {A = F} firstNormal lastNormal
        normal = Id.reverse (normalLine i1)
      open Normalize public using (normal)

      comparison : (fillers : P.ProgramFillers6 V W pair) →
        P.sourceFillers6 V W pair ≡ P.normalizeProgramFillers6 V W pair fillers →
        last ≡ Normalize.lastNormal fillers
      comparison fillers path = Id.castPath {A = F}
        {a = first} {a' = last}
        {b = Normalize.firstNormal fillers} {b' = Normalize.lastNormal fillers}
        source (normal fillers)
        (cong (P.restrictFillers6 {U = U} {V = V} {W = W} inclusion pair) path)

