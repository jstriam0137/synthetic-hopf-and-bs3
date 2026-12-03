{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.EMAdmissiblePrimitiveSlice where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; discreteℕ; isSetℕ)
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Data.FinSet.Base using (isFinOrd)
open import Cubical.Data.FinSet.Constructors using (isFinOrdΣ)
open import Cubical.Data.SumFin.Properties using (FinData≃SumFin)
open import Cubical.Relation.Nullary.DecidablePropositions using (DecProp→isFinOrd)
import Cubical.Data.FinData.Base as F
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomGr)
open import HopfInvariantOne.Algebra.ProjectiveLeadingCartanStep using (Heights; Lex)
open import HopfInvariantOne.Algebra.AdmissibleWords using (Word)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Serre.BorelAdmissibleCoverage as Coverage
import HopfInvariantOne.Geometry.EMAdmissibleCobarWeights as Weights
import HopfInvariantOne.Geometry.ProjectivePrimitiveWordMatrix as Words
import HopfInvariantOne.Geometry.UniversalProjectiveWordReadback as Read

module At (k D : ℕ) where
  module W = Weights.At k D using (module H; module Fd; module C; letter; degree; labeled)
  module P = Words.At k using (X; module I; module K; module T; key; injective; diagonal; above; raw; entry)
  private module C = Coverage.At k D using (distinct)
  n = W.Fd.n
  Label = F.Fin W.Fd.count
  degree = W.H.internal
  B = P.T.U.Space
  X = P.X
  value : Label → Σ ℕ (λ d → coHom d ℤ/2 B)
  value i = W.C.value (W.letter i)
  Slice : ℕ → Type₀
  Slice d = Σ[ i ∈ Label ] degree i ≡ d
  module Test = Read.At.Test X n using (pull)
  pull : (d : ℕ) → AbGroupHom (coHomGr d ℤ/2 B) (coHomGr d ℤ/2 X)
  pull = Test.pull P.I.class

  module In (d : ℕ) where
    order : isFinOrd (Slice d)
    order = isFinOrdΣ Label (W.Fd.count , FinData≃SumFin) _ λ i →
      DecProp→isFinOrd (((degree i ≡ d) , isSetℕ _ _) , discreteℕ (degree i) d)
    label : Slice d → Word
    label j = W.Fd.label (j .fst) .fst
    key : Slice d → Heights n
    key j = P.key (W.Fd.label (j .fst))
    distinct : ∀ i j → key i ≡ key j → i ≡ j
    distinct i j e = Σ≡Prop (λ _ → isSetℕ _ _) (C.distinct (i .fst) (j .fst)
      (cong (Coverage.upper n) (P.injective (W.Fd.label (i .fst)) (W.Fd.label (j .fst)) e)))
    degree-path : (j : Slice d) → value (j .fst) .fst ≡ d
    degree-path j = W.degree (j .fst) ∙ j .snd
    class : Slice d → coHom d ℤ/2 B
    class j = subst (λ u → coHom u ℤ/2 B) (degree-path j) (value (j .fst) .snd)
    projective-class : Slice d → coHom d ℤ/2 X
    projective-class j = pull d .fst (class j)
    raw : (i : Slice d) → AbGroupHom (coHomGr d ℤ/2 X) Scalars
    raw i = P.K.ρ (W.Fd.label (i .fst)) d
    private
      tagged : (j : Slice d) → P.T.U.generator (label j) ≡ (d , class j)
      tagged j = W.labeled (j .fst) ∙ (λ z → degree-path j z , subst-filler (λ u → coHom u ℤ/2 B)
        (degree-path j) (value (j .fst) .snd) z)
      entry : ∀ i j → raw i .fst (projective-class j) ≡ P.entry (W.Fd.label (i .fst)) (W.Fd.label (j .fst))
      entry i j = cong (λ z → P.raw (W.Fd.label (i .fst)) (z .fst) .fst (z .snd)) (sym (tagged j))
    diagonal : ∀ i → raw i .fst (projective-class i) ≡ true
    diagonal i = entry i i ∙ P.diagonal (W.Fd.label (i .fst))
    above : ∀ i j → Lex (key j) (key i) → raw i .fst (projective-class j) ≡ false
    above i j lt = entry i j ∙ P.above (W.Fd.label (i .fst)) (W.Fd.label (j .fst)) lt
