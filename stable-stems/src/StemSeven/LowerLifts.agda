{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.LowerLifts where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import StemSeven.HighFirstStage as First

private
  module Span21 where
    -- Adapted from StemThree.LowSpan24 for the enlarged observation stage.

    open import Cubical.Foundations.Equiv using (_≃_; invEq; secEq)
    open import Cubical.Data.Nat using (ℕ; _+_; isSetℕ)
    open import Cubical.Data.Nat.Order using (<→≢)
    open import Cubical.Data.Fin.Base using (fzero; fsuc)
    open import Cubical.Data.Fin.Properties using (isContrFin1)
    open import Cubical.Data.Bool using (true; false)
    open import Cubical.Data.List.Base using (List; []; _∷_)
    open import Cubical.Data.Unit using (Unit; tt)
    open import Cubical.Data.Sigma using (_×_)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isSurjective)
    open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom; isInjective→isMono)
    import HopfInvariantOne.Geometry.StableWordInduction as WordInduction
    open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
    open import Cubical.Homotopy.Connected using (isConnectedSubtr)
    open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
    open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomRedGr; coHomFun∙; coHomHom∙; 0ₕ∙)
    import Cubical.HITs.SetTruncation as ST
    import HopfInvariantOne.Algebra.AdmissibleWords as Words
    import HopfInvariantOne.Algebra.BoundedAdmissibleCandidates as Cases
    import HopfInvariantOne.Algebra.AdemWordCancellation as Check
    import HopfInvariantOne.SteenrodSource.TotalSquares as Total
    import HopfInvariantOne.SteenrodSource.TotalAdem as Adem
    import HopfInvariantOne.Geometry.TotalModTwoExponent as Exp
    import HopfInvariantOne.Geometry.ReducedSquaresIntoTotal as Raw
    import HopfInvariantOne.Geometry.StableReducedWordInclusion as Red
    import HopfInvariantOne.Geometry.StableSyntheticCohomologyOperations as Stable
    import HopfInvariantOne.Geometry.FiniteEMTower as EM
    import HopfInvariantOne.Geometry.FiniteEMConnectivity as Conn
    import HopfInvariantOne.Geometry.CofiberCohomologyExact as Fun
    import HopfInvariantOne.Geometry.CohomologyLayerComplex as LC
    import HopfInvariantOne.Geometry.SteenrodConnecting as Sq

    open Sq using (SqRed⁺; SqRed⁺-natural)

    private
      module I = First.I using (coordinates; coordinate; observations; other-degree; module S; module C)
      K = EM∙ ℤ/2 20
      Product = EM.EMProduct I.coordinates
      fundamental : coHomRed 20 ℤ/2 K
      fundamental = ST.∣ idfun∙ K ∣₂
      read : I.C.Cofiber →∙ K
      read = I.coordinate ∘∙ I.S.layer-evaluation
      module F22 = Fun.Functor ℤ/2 22
      module Range = Conn.StageConnectivity.Range I.observations 19 19
        (isConnectedSubtr 20 1 (sphereConnected 20))
        (λ _ → 0 , refl) (λ _ → 0 , refl) (λ _ → 18 , refl)
        using (layer-cohomology-equivalence; layer-cohomology-is-actual-pullback)
      abstract
        layer-chart : coHomRed 22 ℤ/2 Product ≃ coHomRed 22 ℤ/2 I.C.Cofiber
        layer-chart = Range.layer-cohomology-equivalence ℤ/2 22 (16 , refl) .fst
        layer-agrees : (x : coHomRed 22 ℤ/2 Product) → layer-chart .fst x ≡
          coHomFun∙ 22 I.S.layer-evaluation x
        layer-agrees = funExt⁻ (Range.layer-cohomology-is-actual-pullback ℤ/2 22 (16 , refl))
      insert : K →∙ Product
      insert .fst x _ = x
      insert .snd = refl
      singleton-section : (x : coHomRed 22 ℤ/2 Product) →
        coHomFun∙ 22 I.coordinate (coHomFun∙ 22 insert x) ≡ x
      singleton-section x = F22.compose I.coordinate insert x
        ∙ F22.homotopy (insert ∘∙ I.coordinate) (idfun∙ Product)
          (λ a → funExt λ j → cong a (isContrFin1 .snd j)) x ∙ F22.identity Product x

      represents : (x : coHomRed 22 ℤ/2 I.C.Cofiber) →
        Σ[ z ∈ coHomRed 22 ℤ/2 K ] coHomFun∙ 22 read z ≡ x
      represents x = coHomFun∙ 22 insert z ,
        sym (F22.compose I.S.layer-evaluation I.coordinate (coHomFun∙ 22 insert z))
        ∙ cong (coHomFun∙ 22 I.S.layer-evaluation) (singleton-section z)
        ∙ sym (layer-agrees z) ∙ secEq layer-chart x
        where z = invEq layer-chart x

      restriction-vanishes : (x : coHomRed 21 ℤ/2 (S₊∙ 20)) →
        coHomFun∙ 21 I.S.projection x ≡ 0ₕ∙ 21
      restriction-vanishes x = cong (coHomFun∙ 21 I.S.projection)
        (I.other-degree 20 (λ p → <→≢ (0 , refl) (sym p)) x)
        ∙ IsGroupHom.pres1 (coHomHom∙ {G = ℤ/2} 21 I.S.projection .snd)

      module Basis = Stable.At 19 2 (17 , refl) using (Word; word)
      module W = Red.At K using (module Data)
      pull = coHomFun∙ {G = ℤ/2} 22 read
      pull-fundamental : coHomFun∙ 20 read fundamental ≡ First.u
      pull-fundamental = cong ST.∣_∣₂ (∘∙-idʳ read)

      pull-two : pull (SqRed⁺ 20 2 fundamental) ≡ SqRed⁺ 20 2 First.u
      pull-two = SqRed⁺-natural 20 2 read fundamental ∙ cong (SqRed⁺ 20 2) pull-fundamental

      strip : (p : 22 ≡ 22) (x : coHomRed 22 ℤ/2 K) →
        subst (λ d → coHomRed d ℤ/2 K) p x ≡ x
      strip p x = cong (λ e → subst (λ d → coHomRed d ℤ/2 K) e x) (isSetℕ 22 22 p refl)
        ∙ substRefl x

    module At (r : First.Stage.R.RealizationData) where
      module F = First.Stage.R.Chosen r using (module S; module C; layer-generator; differential-on-generator)
      private
        module Connecting = LES.Sequence I.S.projection ℤ/2 21
          using (connecting; connecting-injective-if-restriction-zero)
        module D = LC.Differential F.S.projection I.S.projection ℤ/2 21 using (differential)
        module Layers = Sq.Layers F.S.projection I.S.projection using (Sq-layer-differential)
        module Source = AbGroupStr (coHomRedGr 21 ℤ/2 F.C.Cofiber .snd)
        module Target = AbGroupStr (coHomRedGr 22 ℤ/2 I.C.Cofiber .snd)
        Covered : coHomRed 22 ℤ/2 I.C.Cofiber → Type₀
        Covered = isInIm D.differential

        two : Covered (SqRed⁺ 20 2 First.u)
        two = PT.∣ F.layer-generator (fsuc fzero) , F.differential-on-generator (fsuc fzero) ∣₁

        word-covered : (i : Basis.Word) → Covered (pull (Basis.word i))
        word-covered (w , admissible , same) = select (Cases.enumerates 2 w admissible same) listed same
          where
          WordCovered : Words.Word → Type₀
          WordCovered w = (p : Words.degree w ≡ 2) → Covered (pull (W.Data.word 20 w fundamental 2 p))

          AllCovered : List Words.Word → Type₀
          AllCovered [] = Unit
          AllCovered (w ∷ ws) = WordCovered w × AllCovered ws

          select : {w : Words.Word} {ws : List Words.Word} → Cases.Member w ws → AllCovered ws → WordCovered w
          select Cases.here all = fst all
          select (Cases.next m) all = select m (snd all)

          listed : AllCovered (Cases.candidates 2 2 4)
          listed = (λ p → subst Covered
            (sym (cong pull (strip (Red.output-degree 20 (2 ∷ []) ∙ cong (20 +_) p)
              (SqRed⁺ 20 2 fundamental)) ∙ pull-two)) two) , tt

        covers-em : (x : coHomRed 22 ℤ/2 K) → Covered (pull x)
        covers-em = WordInduction.At.IntoImage.covers 19 2 (17 , refl)
          D.differential (coHomHom∙ 22 read) (λ w p a → word-covered (w , a , p))

        covers-layer : isSurjective D.differential
        covers-layer x = subst Covered (snd (represents x)) (covers-em (fst (represents x)))

      abstract
        span : isSurjective (coHomHom∙ {G = ℤ/2} 21 F.C.quotient)
        span y = PT.map (λ { (z , p) → z , isInjective→isMono Connecting.connecting
          (Connecting.connecting-injective-if-restriction-zero restriction-vanishes)
          {x = coHomFun∙ 21 F.C.quotient z} {y = y} p })
          (covers-layer (Connecting.connecting .fst y))

-- Discharge the two lower lifts in the fourth-stage argument using
-- the degree 21 and 24 span calculations for the actual first stage.
open import Cubical.Data.Nat using (suc)
open import Cubical.Data.Fin.Base using (Fin; fzero; fsuc)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomRedGr; coHomFun∙; 0ₕ∙)
import HopfInvariantOne.Geometry.SteenrodLayerRealization as Real
import HopfInvariantOne.Geometry.GradedSquareSpan as Gr
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
import StemSeven.HighSecondStage as Second
import StemSeven.HighObservationExpressions as W
import StemSeven.HighRelationClosure as Low
import StemSeven.EleventhClosure as E
import StemSeven.FourthDetection as Test

import StemSeven.Span24 as Cover24
import StemThree.LowSyzygyClosure as Six
import StemThree.LowObservationExpressions as LowW
open import StemSeven.Sixty using (span)

private
  module Closure (X : Pointed₀) (g : W.E.Generators (Real.CohomologySquares X)) where
    source = Real.CohomologySquares X
    target = Gr.shift source
    columns : W.T.Generators target
    columns j = W.E.evaluate source g (W.relation j)
    low : LowW.E.Generators source
    low (0 , _) = g fzero
    low (1 , _) = g (fsuc fzero)
    low (suc (suc _) , _) = g (fsuc (fsuc fzero))
    module H = AbGroupStr (coHomRedGr 21 ℤ/2 X .snd)
    abstract
      closes3 : W.T.evaluate target columns E.t₃ ≡ 0ₕ∙ 22
      closes3 = cong (λ x → AbGroupStr._+_ (coHomRedGr 22 ℤ/2 X .snd) (SqRed⁺ 21 1 x) (0ₕ∙ 22)) (H.+IdR _)
        ∙ Low.At.closes2 X (g fzero)
      closes6 : W.T.evaluate target columns E.t₆ ≡ 0ₕ∙ 25
      closes6 = Six.At.closes X low

module At (r : First.Stage.R.RealizationData) (s : Second.At.Stage.R.RealizationData r) where
  module V = Test.At r s (span r s)
  private
    module F = First.Stage.R.Chosen r
    module P = Second.At r
    module G = P.Stage.R.Chosen s
    module D = P.Stage.Chosen s
    module Cl = Closure F.C.Cofiber F.layer-generator
    module Z = E.At G.C.Cofiber G.layer-generator
    restriction₃ : coHomFun∙ 21 G.C.quotient (Z.columns fzero) ≡ 0ₕ∙ 21
    restriction₃ = LES.Sequence.connecting-injective-if-quotient-surjective
      F.S.projection ℤ/2 21 (Span21.At.span r) _
      (D.differential-on-expression E.t₃ ∙ Cl.closes3)
    restriction₆ : coHomFun∙ 24 G.C.quotient (Z.columns (fsuc fzero)) ≡ 0ₕ∙ 24
    restriction₆ = LES.Sequence.connecting-injective-if-quotient-surjective
      F.S.projection ℤ/2 24 (Cover24.At.span r) _
      (D.differential-on-expression E.t₆ ∙ Cl.closes6)

  abstract
    lower-lifts : V.TestAt.Comparison → PT.∥ V.Data ∥₁
    lower-lifts compare = PT.map2 (λ a b → a , b , compare)
      (LES.Sequence.kernel-quotient-image-connecting G.S.projection ℤ/2 20 (Z.columns fzero) restriction₃)
      (LES.Sequence.kernel-quotient-image-connecting G.S.projection ℤ/2 23 (Z.columns (fsuc fzero)) restriction₆)
