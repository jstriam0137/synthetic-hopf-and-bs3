{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Refinement.Retained.CarrierRefinementRetainedIdentity7 where

-- Reuse checked constant-body Path laws through ordinary fibrant
-- constructor certificates. The constructor is checked at a fresh
-- interval; evaluation at an endpoint gives the cached equality.
-- No arbitrary conversion from Path to a judgmental equality is used.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ)
import Hopf.Foundations.InductiveIdentity as Id
import Hopf.Carriers.Refinement.Retained.CarrierRefinementRetained7 as Retained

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
  module LP = B.LP using (TotalProgram7; mapTotal7; restrictTotal7)
  module Target = B.Target using (const9)

  module Solid (solidK : (p : C) → isEquiv (Target.const9 (K p) {X = X})) where
    module P = B.Solid solidK using (ProgramFillers7; WholeFillers7; sourceFillers7;
      normalizeProgramFillers7; restrictFillers7; restrictProgramFillers7;
      preFillers7; preProgramFillers7; module NormalizeAmbient; sourceAmbient7; normalizeAmbient7;
      sourceRestriction7; normalizeRestriction7)

    module Ambient (U : SP.Region) (V W : SP.Ambient)
      (inclusion : SP.Inc V W) (pair : LP.TotalProgram7 U V) where
      mappedPair = LP.mapTotal7 {U = U} {V = V} {W = W} inclusion pair
      F = P.WholeFillers7 U W mappedPair
      first = P.preFillers7 U V W inclusion pair (P.sourceFillers7 U V pair)
      last = P.sourceFillers7 U W mappedPair
      sourceLine : (i : I) → Id.Identity {A = F}
        (P.sourceAmbient7 U V W inclusion pair i) first
      sourceLine i = Id.identity {A = F} {x = first}
      source : Id.Identity {A = F} first last
      source = Id.reverse (sourceLine i1)

      anyComparison : (value : P.WholeFillers7 U V pair) →
        P.sourceFillers7 U V pair ≡ value → last ≡ P.preFillers7 U V W inclusion pair value
      anyComparison value path = Id.castPath {A = F} {a = first} {a' = last}
        {b = P.preFillers7 U V W inclusion pair value} {b' = P.preFillers7 U V W inclusion pair value}
        source Id.identity (cong (P.preFillers7 U V W inclusion pair) path)

      module Normalize (fillers : P.ProgramFillers7 U V pair) where
        firstNormal = P.preFillers7 U V W inclusion pair
          (P.normalizeProgramFillers7 U V pair fillers)
        lastNormal = P.normalizeProgramFillers7 U W mappedPair
          (P.preProgramFillers7 U V W inclusion pair fillers)
        normal : Id.Identity {A = F} firstNormal lastNormal
        normal = P.NormalizeAmbient.certificate U V W inclusion pair fillers
      open Normalize public using (normal)

      comparison : (fillers : P.ProgramFillers7 U V pair) →
        P.sourceFillers7 U V pair ≡ P.normalizeProgramFillers7 U V pair fillers →
        last ≡ Normalize.lastNormal fillers
      comparison fillers path = Id.castPath {A = F}
        {a = first} {a' = last}
        {b = Normalize.firstNormal fillers} {b' = Normalize.lastNormal fillers}
        source (normal fillers) (cong (P.preFillers7 U V W inclusion pair) path)


    module Restriction {U V : SP.Region} {W : SP.Ambient}
      (inclusion : SP.Include U V) (pair : LP.TotalProgram7 V W) where
      restrictedPair = LP.restrictTotal7 {U = U} {V = V} {W = W} inclusion pair
      F = P.WholeFillers7 U W restrictedPair
      first = P.restrictFillers7 {U = U} {V = V} {W = W} inclusion pair (P.sourceFillers7 V W pair)
      last = P.sourceFillers7 U W restrictedPair
      sourceLine : (i : I) → Id.Identity {A = F}
        (P.sourceRestriction7 {U = U} {V = V} {W = W} inclusion pair i) first
      sourceLine i = Id.identity {A = F} {x = first}
      source : Id.Identity {A = F} first last
      source = Id.reverse (sourceLine i1)

      anyComparison : (value : P.WholeFillers7 V W pair) →
        P.sourceFillers7 V W pair ≡ value →
        last ≡ P.restrictFillers7 {U = U} {V = V} {W = W} inclusion pair value
      anyComparison value path = Id.castPath {A = F} {a = first} {a' = last}
        {b = P.restrictFillers7 {U = U} {V = V} {W = W} inclusion pair value}
        {b' = P.restrictFillers7 {U = U} {V = V} {W = W} inclusion pair value}
        source Id.identity (cong (P.restrictFillers7 {U = U} {V = V} {W = W} inclusion pair) path)

      module Normalize (fillers : P.ProgramFillers7 V W pair) where
        firstNormal = P.restrictFillers7 {U = U} {V = V} {W = W} inclusion pair
          (P.normalizeProgramFillers7 V W pair fillers)
        lastNormal = P.normalizeProgramFillers7 U W restrictedPair
          (P.restrictProgramFillers7 {U = U} {V = V} {W = W} inclusion pair fillers)
        normalLine : (i : I) → Id.Identity {A = F}
          (P.normalizeRestriction7 {U = U} {V = V} {W = W} inclusion pair fillers i) firstNormal
        normalLine i = Id.identity {A = F} {x = firstNormal}
        normal : Id.Identity {A = F} firstNormal lastNormal
        normal = Id.reverse (normalLine i1)
      open Normalize public using (normal)

      comparison : (fillers : P.ProgramFillers7 V W pair) →
        P.sourceFillers7 V W pair ≡ P.normalizeProgramFillers7 V W pair fillers →
        last ≡ Normalize.lastNormal fillers
      comparison fillers path = Id.castPath {A = F}
        {a = first} {a' = last}
        {b = Normalize.firstNormal fillers} {b' = Normalize.lastNormal fillers}
        source (normal fillers)
        (cong (P.restrictFillers7 {U = U} {V = V} {W = W} inclusion pair) path)

