{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.GenuineOperationBarComparison where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.FinData.Base as F
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Algebra.CosimplicialDifferential as Add
import HopfInvariantOne.Algebra.MilnorBigraded as BG
import HopfInvariantOne.Algebra.MilnorPositiveDegreePartition as Partition
import HopfInvariantOne.Geometry.StableMilnorBarCoordinates as A
import HopfInvariantOne.Geometry.StableNormalizedBarWordPairing as W
import HopfInvariantOne.Geometry.ActualBarWordSeparation as Basis
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as Global
import HopfInvariantOne.Geometry.GradedMilnorBarRestriction as Local
import HopfInvariantOne.Geometry.ActualOperationWordBoundary as Op
import HopfInvariantOne.Geometry.CoordinateComplexComparison as Compare
import HopfInvariantOne.Geometry.OrderedWordTensorEvaluation as E
import HopfInvariantOne.Geometry.GlobalOperationWordPolynomial as Read
import HopfInvariantOne.Geometry.ActualWordCofaceMatrix as Merge
import HopfInvariantOne.Geometry.NormalizedOperationWordDifferential as Exact
import HopfInvariantOne.Comparison.Homology as Homology

private
  merged : ∀ {n} (i : F.Fin n) q (w : Op.Tuple (suc n) q) → Read.letters (Op.compose i q w) ≡ Merge.merge i (Read.letters w)
  merged F.zero q w = funExt λ { F.zero → refl ; (F.suc j) → refl }
  merged (F.suc i) q w = funExt λ { F.zero → refl ; (F.suc j) → funExt⁻ (merged i (λ k → q (F.suc k)) (λ k → w (F.suc k))) j }

module In (range : Global.Cutoffs) (d : ℕ) where
  module O = Op.In range using (actual; axes; module Step)
  module G = Global.In range using (slots; module At)
  private
    axes : ∀ n q (label : Basis.Labels (G.slots n q)) → O.actual n q (O.axes n q label) ≡ Basis.words (G.slots n q) label
    axes zero q tt = refl
    axes (suc n) q (u , v) = cong (W.One.admissible (Global.In.slot range (q F.zero)) u ,_) (axes n (λ i → q (F.suc i)) v)

  module ReadAt (n : ℕ) (p : Partition.At.Profile n d) (w : Op.Tuple n (p .fst)) where
    module B = G.At n d using (comparison; lists; module Sum)
    module R = Read.In.At range n d p w using (z; polynomial)
    on-operation : ∀ x → B.comparison .fst .fst x .fst (B.Sum.basis p .fst R.z) ≡ E.read n (Read.letters w) .fst (x .fst .fst)
    on-operation x = Local.At.On.restrict range n d p R.z x ∙ R.polynomial (x .fst .fst)

  module Step (n : ℕ) where
    module S = G.At n d using (comparison; Bar)
    module T = G.At (suc n) d using (comparison; Bar; lists; module Sum)
    module B = O.Step n d using (module J; module Face; source; target; face; differential)
    module Axis (p : B.J.Profile) (label : Basis.Labels (T.lists p)) where
      ss = T.lists p
      z = T.Sum.basis p .fst (Basis.axis ss label)
      w = O.axes (suc n) (p .fst) label
      scalar : AbGroupHom B.target Scalars
      scalar = (λ g → g .fst z) , makeIsGroupHom λ _ _ → refl
      actual : ∀ f → B.differential .fst f .fst z ≡ Add.Summation.sumFin Scalars n (λ i → f .fst (B.Face.output i p label))
      actual f = Add.HomSummation.preserves-sum scalar n (λ i → B.face i .fst f)
        ∙ Add.Summation.sum-cong Scalars n (λ i → B.face i .fst f .fst z) (λ i → f .fst (B.Face.output i p label)) (λ i → B.Face.on-words i p f label)
      entry : (x : BG.N d n .fst) → T.comparison .fst .fst (BG.d d n .fst x) .fst z
        ≡ Add.Summation.sumFin Scalars n (λ i → S.comparison .fst .fst x .fst (B.Face.output i p label))
      entry x = cong (λ v → T.comparison .fst .fst (BG.d d n .fst x) .fst (T.Sum.basis p .fst (A.pure ss (W.input ss v))))
        (sym (axes (suc n) (p .fst) label)) ∙ ReadAt.on-operation (suc n) p w (BG.d d n .fst x)
        ∙ Exact.Exact.differential n (p .fst) w (x .fst .fst)
        ∙ Add.Summation.sum-cong Scalars n (λ i → E.read n (Merge.merge i (Read.letters w)) .fst (x .fst .fst))
          (λ i → S.comparison .fst .fst x .fst (B.Face.output i p label))
          (λ i → cong (λ t → E.read n t .fst (x .fst .fst)) (sym (merged i (p .fst) w))
          ∙ sym (ReadAt.on-operation n (B.Face.q i p) (Op.compose i (p .fst) w) x))
    commutes : ∀ x → T.comparison .fst .fst (BG.d d n .fst x) ≡ B.differential .fst (S.comparison .fst .fst x)
    commutes x = Basis.Total.Into.separates range (suc n) d Scalars (T.comparison .fst .fst (BG.d d n .fst x))
      (B.differential .fst (S.comparison .fst .fst x)) (λ p label → Axis.entry p label x ∙ sym (Axis.actual p label (S.comparison .fst .fst x)))

  module InArity (n : ℕ) where
    private
      module C = Compare.Conjugate (BG.complex d n) (Step.B.source n) (Step.B.target n) (Step.B.target (suc n))
        (Step.S.comparison n) (Step.T.comparison n) (Step.T.comparison (suc n))
        (Step.B.differential n) (Step.B.differential (suc n)) (Step.commutes n) (Step.commutes (suc n))
    complex : Homology.ShortComplex ℓ-zero
    complex = C.target
    chain : Homology.ChainMap (BG.complex d n) complex
    chain = C.comparison
    homology : AbGroupEquiv (BG.CohomologyPositive d n) (Homology.Construction.Homology complex)
    homology = C.homology-equivalence
