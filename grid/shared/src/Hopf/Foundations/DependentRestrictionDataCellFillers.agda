{-# OPTIONS --safe --cubical #-}
module Hopf.Foundations.DependentRestrictionDataCellFillers where

-- One inductive cell retains three kinds of complete data: a path of
-- lower program fillers, a comparison over that path, and a program
-- composition filler whose top is free.  Contractibility comes from the
-- actual lower full-data fibers, never from projected environments.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
import Hopf.Foundations.NormalizedRestrictionDataFillerComparison as Composition

module Cell {ℓP ℓF ℓB : Level}
  (ProgramFamily : I → Type ℓP) (NormalizedFamily : I → Type ℓF)
  (programContr : (i : I) → isContr (ProgramFamily i))
  (normalizedContr : (i : I) → isContr (NormalizedFamily i))
  (normalize : (i : I) → ProgramFamily i → NormalizedFamily i)
  (source : (i : I) → NormalizedFamily i)
  (first : ProgramFamily i0) (last : ProgramFamily i1)
  (firstComparison : source i0 ≡ normalize i0 first)
  (lastComparison : source i1 ≡ normalize i1 last)
  (B : Type ℓB) (program : (i : I) → ProgramFamily i → B)
  (target : B) (tail : program i1 last ≡ target) where

  ProgramLine : Type ℓP
  ProgramLine = PathP ProgramFamily first last

  programLineContr : isContr ProgramLine
  programLineContr = isOfHLevelPathP 0 (programContr i1) first last

  ComparisonLine : ProgramLine → Type ℓF
  ComparisonLine p = PathP (λ i → source i ≡ normalize i (p i))
    firstComparison lastComparison

  comparisonLineContr : (p : ProgramLine) → isContr (ComparisonLine p)
  comparisonLineContr p = isOfHLevelPathP 0
    (isContr→isContrPath (normalizedContr i1) (source i1) (normalize i1 last))
    firstComparison lastComparison

  projectedProgramLine : ProgramLine → program i0 first ≡ program i1 last
  projectedProgramLine p i = program i (p i)

  ProgramFiller : ProgramLine → Type ℓB
  ProgramFiller p = Composition.Fillers (projectedProgramLine p) tail

  programFillerContr : (p : ProgramLine) → isContr (ProgramFiller p)
  programFillerContr p = Composition.fillersContractible (projectedProgramLine p) tail

  Data : Type (ℓ-max ℓP (ℓ-max ℓF ℓB))
  Data = Σ ProgramLine (λ p → Σ (ComparisonLine p) (λ _ → ProgramFiller p))

  contractible : isContr Data
  contractible = isContrΣ programLineContr λ p →
    isContrΣ (comparisonLineContr p) λ _ → programFillerContr p

  lowerProgramLine : Data → ProgramLine
  lowerProgramLine = fst

  lowerComparisonLine : (d : Data) → ComparisonLine (lowerProgramLine d)
  lowerComparisonLine d = fst (snd d)

  compositionFiller : (d : Data) → ProgramFiller (lowerProgramLine d)
  compositionFiller d = snd (snd d)

  top : Data → program i0 first ≡ target
  top d = fst (compositionFiller d)

  square : (d : Data) → PathP (λ i → program i0 first ≡ tail i)
    (projectedProgramLine (lowerProgramLine d)) (top d)
  square d = snd (compositionFiller d)

  -- Prescribing the first two retained fields leaves only a free-top
  -- composition filler. This relative fiber is still contractible.
  withLowerData : (p : ProgramLine) → ComparisonLine p → ProgramFiller p → Data
  withLowerData p q filler = p , q , filler

  retainedProgram : (p : ProgramLine) (q : ComparisonLine p) (filler : ProgramFiller p) →
    lowerProgramLine (withLowerData p q filler) ≡ p
  retainedProgram p q filler = refl

  retainedComparison : (p : ProgramLine) (q : ComparisonLine p) (filler : ProgramFiller p) →
    lowerComparisonLine (withLowerData p q filler) ≡ q
  retainedComparison p q filler = refl
