{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Refinement.Retained.CarrierRefinementRetainedComposition6 where

-- Typed constructor caches for the actual structural data-map laws.
-- Identity is the ordinary fibrant inductive equality, not SSet or a
-- rewrite rule. These declarations must themselves be kernel checked.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ)
import Hopf.Foundations.InductiveIdentity as Id
import Hopf.Foundations.InductiveIdentityComposition as IdComp
import Hopf.Foundations.InductiveIdentityRight as Right
import Hopf.Carriers.Induction.CarrierRefinementRetained6 as Retained
import Hopf.Carriers.Refinement.Retained.CarrierRefinementRetainedIdentity6 as Cached

private
  castSecond : ∀ {ℓ ℓ'} {A : Type ℓ} {B : A → Type ℓ'}
    (left right : Σ A B) → Id.Identity (fst left) (fst right) → B (fst right)
  castSecond {B = B} left right proof = Id.cast B proof (snd left)

  pairFromPieces : ∀ {ℓ ℓ'} {A : Type ℓ} {B : A → Type ℓ'}
    (left right : Σ A B) (first : Id.Identity (fst left) (fst right)) →
    Id.Identity (castSecond left right first) (snd right) → Id.Identity left right
  pairFromPieces {B = B} left right first second =
    IdComp.pairIdentity {B = B} first (snd left) (snd right) second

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
    using (module SP; module LP; module Target; module Solid; lowerPair)
  module SP = B.SP using (Region; Ambient; Inc; Include; Certificate; Below)
  module LP = B.LP using (TotalProgram6; mapTotal6; restrictTotal6; cellProgram6)
  module Target = B.Target using (const9)

  module Solid (solidK : (p : C) → isEquiv (Target.const9 (K p) {X = X})) where
    module Cache = Cached.Construction.Solid C D pr le weak rank ident tf tl tw dim
      T K propT propK insideT insideK j X solidK using (module Ambient; module Restriction)
    module P = B.Solid solidK using (module P; module Actions; ProgramBase6; module ProgramCell;
      ProgramFillers6; WholeFillers6; sourceFillers6; normalizeProgramFillers6;
      restrictFillers6; restrictProgramFillers6; preFillers6; preProgramFillers6)

    module Composition (U : SP.Region) (V W Z : SP.Ambient)
      (first : SP.Inc V W) (second : SP.Inc W Z) (pair : LP.TotalProgram6 U V) where
      combined : SP.Inc V Z
      combined d v = second d (first d v)
      middle = LP.mapTotal6 {U = U} {V = V} {W = W} first pair
      final = LP.mapTotal6 {U = U} {V = V} {W = Z} combined pair

      private
        module ProgramProof (fillers : P.ProgramFillers6 U V pair) where
          left = P.preProgramFillers6 U W Z second middle
            (P.preProgramFillers6 U V W first pair fillers)
          right = P.preProgramFillers6 U V Z combined pair fillers
          module F5 = P.P using (ProgramFillers5; sourceFillers5; normalizeProgramFillers5)
          module A5 = P.Actions.Composition U V W Z first second (B.lowerPair pair)
            using (program; comparison)
          Lower = F5.ProgramFillers5 U Z (B.lowerPair final)
          Comparison : Lower → Type ℓ
          Comparison lower = F5.sourceFillers5 U Z (B.lowerPair final)
            ≡ F5.normalizeProgramFillers5 U Z (B.lowerPair final) lower
          baseIdentity : Id.Identity {A = P.ProgramBase6 U Z final} (fst left) (fst right)
          baseIdentity = IdComp.pairIdentity {A = Lower} {B = Comparison}
            {a = fst (fst left)} {a' = fst (fst right)}
            (A5.program (fst (fst fillers))) (snd (fst left)) (snd (fst right))
            (A5.comparison (fst (fst fillers)) (snd (fst fillers)))
          Cells : P.ProgramBase6 U Z final → Type ℓ
          Cells base = (p : C) (r : rank p ≡ 5) (u : SP.Certificate U p) →
            P.ProgramCell.Data U Z final base p r u
          mappedCells : Cells (fst right)
          mappedCells = Id.cast Cells baseIdentity (snd left)

          module OneCell (p : C) (r : rank p ≡ 5) (u : SP.Certificate U p) where
            leftCell = mappedCells p r u
            rightCell = snd right p r u
            originalPath = LP.cellProgram6 (snd pair) p r u
            originalCell = snd fillers p r u
            leftLine = fst leftCell
            rightLine = fst rightCell
            programPoint : (i : I) → Id.Identity (leftLine i) (rightLine i)
            programPoint i = P.Actions.Composition.program (SP.Below p) V W Z first second
              (originalPath i) (fst originalCell i)
            programPath : leftLine ≡ rightLine
            programPath j i = Right.rightPath
              {x = leftLine i} {y = rightLine i} (programPoint i) j
            programAt : (j : I) → Id.Identity (programPath j) rightLine
            programAt j = Id.identity {x = rightLine}
            lineIdentity : Id.Identity leftLine rightLine
            lineIdentity = programAt i0
            leftRest = castSecond leftCell rightCell lineIdentity
            rightRest = snd rightCell
            leftComparison = fst leftRest
            rightComparison = fst rightRest
            comparisonPoint : (i : I) → Id.Identity (leftComparison i) (rightComparison i)
            comparisonPoint i = P.Actions.Composition.comparison (SP.Below p) V W Z first second
              (originalPath i) (fst originalCell i) (fst (snd originalCell) i)
            comparisonPath : leftComparison ≡ rightComparison
            comparisonPath j i = Right.rightPath
              {x = leftComparison i} {y = rightComparison i} (comparisonPoint i) j
            comparisonAt : (j : I) → Id.Identity (comparisonPath j) rightComparison
            comparisonAt j = Id.identity {x = rightComparison}
            comparisonIdentity : Id.Identity leftComparison rightComparison
            comparisonIdentity = comparisonAt i0
            leftFiller = castSecond leftRest rightRest comparisonIdentity
            rightFiller = snd rightRest
            fillerIdentity : Id.Identity leftFiller rightFiller
            fillerIdentity = Id.identity {x = rightFiller}
            restIdentity : Id.Identity leftRest rightRest
            restIdentity = pairFromPieces leftRest rightRest comparisonIdentity fillerIdentity
            cellIdentity : Id.Identity leftCell rightCell
            cellIdentity = pairFromPieces leftCell rightCell lineIdentity restIdentity

          cellsPath : mappedCells ≡ snd right
          cellsPath j p r u = Right.rightPath
            {x = mappedCells p r u} {y = snd right p r u} (OneCell.cellIdentity p r u) j
          cellsAt : (j : I) → Id.Identity (cellsPath j) (snd right)
          cellsAt j = Id.identity {x = snd right}
          cellsIdentity : Id.Identity mappedCells (snd right)
          cellsIdentity = cellsAt i0
          certificate : Id.Identity left right
          certificate = pairFromPieces left right baseIdentity cellsIdentity

      program : (fillers : P.ProgramFillers6 U V pair) →
        Id.Identity {A = P.ProgramFillers6 U Z final}
          (P.preProgramFillers6 U W Z second middle (P.preProgramFillers6 U V W first pair fillers))
          (P.preProgramFillers6 U V Z combined pair fillers)
      program fillers = ProgramProof.certificate fillers

      private
        programStrict : (fillers : P.ProgramFillers6 U V pair) (i : I) →
          Id.Identity (Right.rightPath (program fillers) i)
            (P.preProgramFillers6 U V Z combined pair fillers)
        programStrict fillers i = Id.identity
          {x = P.preProgramFillers6 U V Z combined pair fillers}

      normalized : (fillers : P.WholeFillers6 U V pair) →
        Id.Identity {A = P.WholeFillers6 U Z final}
          (P.preFillers6 U W Z second middle (P.preFillers6 U V W first pair fillers))
          (P.preFillers6 U V Z combined pair fillers)
      normalized fillers = Id.identity {A = P.WholeFillers6 U Z final}
        {x = P.preFillers6 U V Z combined pair fillers}

      module Comparison (fillers : P.ProgramFillers6 U V pair)
        (path : P.sourceFillers6 U V pair ≡ P.normalizeProgramFillers6 U V pair fillers) where
        firstComparisonRaw = Cache.Ambient.comparison U W Z second middle
          (P.preProgramFillers6 U V W first pair fillers)
          (Cache.Ambient.comparison U V W first pair fillers path)
        lastComparison = Cache.Ambient.comparison U V Z combined pair fillers path
        Space = P.sourceFillers6 U Z final ≡ P.normalizeProgramFillers6 U Z final
          (P.preProgramFillers6 U V Z combined pair fillers)
        firstComparison : Space
        firstComparison = Id.cast (λ value → P.sourceFillers6 U Z final ≡ value)
          (Id.apply (P.normalizeProgramFillers6 U Z final)
            (program fillers)) firstComparisonRaw
        pointIdentity : (i : I) → Id.Identity {A = P.WholeFillers6 U Z final}
          (firstComparison i) (lastComparison i)
        pointIdentity i = normalized (path i)
        pointStrict : (i j : I) →
          Id.Identity (Right.rightPath (pointIdentity i) j) (lastComparison i)
        pointStrict i j = Id.identity {x = lastComparison i}
        square : Path Space firstComparison lastComparison
        square j i = Right.rightPath
          {x = firstComparison i} {y = lastComparison i} (pointIdentity i) j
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
        pointIdentity : (i : I) → Id.Identity {A = P.WholeFillers6 U Z final}
          (firstComparison i) (lastComparison i)
        pointIdentity i = normalized (path i)
        pointStrict : (i j : I) →
          Id.Identity (Right.rightPath (pointIdentity i) j) (lastComparison i)
        pointStrict i j = Id.identity {x = lastComparison i}
        square : Path Space firstComparison lastComparison
        square j i = Right.rightPath
          {x = firstComparison i} {y = lastComparison i} (pointIdentity i) j
        lineIdentity : (j : I) → Id.Identity {A = Space} (square j) lastComparison
        lineIdentity j = Id.identity {A = Space} {x = lastComparison}
        certificate : Id.Identity {A = Space} firstComparison lastComparison
        certificate = lineIdentity i0
      open Comparison public using () renaming (certificate to comparison)
