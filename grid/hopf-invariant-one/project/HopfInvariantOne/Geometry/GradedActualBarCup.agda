{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.GradedActualBarCup where

open import Cubical.Foundations.Prelude hiding (I)
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Bool using (true; Bool; _and_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_)
import Cubical.Data.FinData.Base as F
import Cubical.Data.Vec as V
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.TensorProduct
open import Cubical.Algebra.Group.MorphismProperties using (GroupHom≡; compGroupHom; compGroupEquiv; invGroupEquiv; GroupEquiv→GroupHom)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Algebra.DependentDirectSumGrouping as Flat
import HopfInvariantOne.Algebra.DirectSumEquivalences as Change
import HopfInvariantOne.Algebra.TensorF2Bases as Tensor
import HopfInvariantOne.Algebra.TensorF2BasisComputation as Compute
import HopfInvariantOne.Algebra.TensorBasisAgreement as Agree
import HopfInvariantOne.Algebra.ScalarBasisRead as Interpolate
import HopfInvariantOne.Algebra.MilnorBigraded as BG
import HopfInvariantOne.Algebra.MilnorBigradedMultiplication as Cup
import HopfInvariantOne.Algebra.MilnorFullCofaces as Full
import HopfInvariantOne.Algebra.MilnorPositiveDegreePartition as Partition
import HopfInvariantOne.Geometry.StableMilnorBarCoordinates as A
import HopfInvariantOne.Geometry.ActualBarWordSeparation as Words
import HopfInvariantOne.Geometry.StableNormalizedBarWordPairing as W
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as Global
import HopfInvariantOne.Geometry.GradedMilnorBarRestriction as Local
import HopfInvariantOne.Geometry.GlobalOperationWordPolynomial as Polynomial
import HopfInvariantOne.Geometry.OrderedWordTensorEvaluation as E
import HopfInvariantOne.Geometry.ActualOperationWordBoundary as Op
import HopfInvariantOne.Geometry.StableMilnorBarCupEvaluation as Product
import HopfInvariantOne.Geometry.StableMilnorCobarWordFaces as Test
import HopfInvariantOne.Geometry.ActualBarTensorCup as Scalar

module In (range : Global.Cutoffs) where
  module G = Global.In range using (slots; slot; module At)
  module O = Op.In range using (axes; actual)
  private
    axes : ∀ n q (label : Words.Labels (G.slots n q)) → O.actual n q (O.axes n q label) ≡ Words.words (G.slots n q) label
    axes zero q tt = refl
    axes (suc n) q (u , v) = cong (W.One.admissible (G.slot (q F.zero)) u ,_) (axes n (λ i → q (F.suc i)) v)

  module At (n d : ℕ) where
    module B = G.At n d using (Bar; lists; module Sum; comparison)
    module P = Partition.At n d using (Profile)
    L : P.Profile → Type₀
    L p = Words.Labels (B.lists p)
    I = Σ P.Profile L
    module S = Flat.At P.Profile L (λ _ _ → Scalars)
    private module C = Change.Components P.Profile (λ p → A.Bar (B.lists p)) S.Fiber.Total (λ p → Words.chart (B.lists p))
    chart : AbGroupEquiv B.Bar S.Flat.Total
    chart = compGroupEquiv C.equivalence (invGroupEquiv S.equivalence)
    axis : I → B.Bar .fst
    axis (p , i) = B.Sum.basis p .fst (Words.axis (B.lists p) i)
    computes : ∀ j → chart .fst .fst (axis j) ≡ S.Flat.basis j .fst true
    computes (p , i) = cong (S.row p .fst) (Words.computes (B.lists p) i)
    tape : I → E.Tape n
    tape (p , i) = Polynomial.letters (O.axes n (p .fst) i)
    evaluates : ∀ j x → B.comparison .fst .fst x .fst (axis j) ≡ E.read n (tape j) .fst (x .fst .fst)
    evaluates (p , i) x = cong (λ v → B.comparison .fst .fst x .fst (B.Sum.basis p .fst (A.pure ss (W.input ss v))))
      (sym (axes n (p .fst) i)) ∙ Local.At.On.restrict range n d p R.z x ∙ R.polynomial (x .fst .fst)
      where
      ss = B.lists p
      module R = Polynomial.In.At range n d p (O.axes n (p .fst) i) using (z; polynomial)

  module Pair (n m d e : ℕ) where
    module S = At n d
    module T = At m e
    I = S.I × T.I
    Carrier = S.B.Bar ⨂ T.B.Bar
    private
      module Chart = Tensor.Construction S.I T.I S.B.Bar T.B.Bar S.chart T.chart
      module Axis = Compute.Construction S.I T.I S.B.Bar T.B.Bar S.chart T.chart
      module TestPairs = Agree.At.Bases S.I T.I S.B.Bar T.B.Bar (invGroupEquiv S.chart) (invGroupEquiv T.chart)
      realized : ∀ i j → TestPairs.pair i j ≡ (S.axis i ⊗ T.axis j)
      realized i j = cong₂ (_⊗_ {AGr = S.B.Bar} {BGr = T.B.Bar})
        (cong (invEq (S.chart .fst)) (sym (S.computes i)) ∙ retEq (S.chart .fst) (S.axis i))
        (cong (invEq (T.chart .fst)) (sym (T.computes j)) ∙ retEq (T.chart .fst) (T.axis j))
    module Cell (i : S.I) (j : T.I) where
      t = S.tape i
      u = T.tape j
      module P = Product.At.Product (E.size n t) (E.size m u) n m (E.blocks n t) (E.blocks m u)
      read = Test.At.Read.reader (E.size n t + E.size m u) (E.grade n t V.++ E.grade m u) P.blocks
      product : ∀ x y → read .fst (Cup.product d e n m x y .fst .fst)
        ≡ S.B.comparison .fst .fst x .fst (S.axis i) and T.B.comparison .fst .fst y .fst (T.axis j)
      product x y = P.normalized (E.grade n t) (E.grade m u) (x .fst) (y .fst) ∙ sym (cong₂ _and_ (S.evaluates i x) (T.evaluates j y))
    value : Full.A (n + m) .fst → I → Bool
    value z (i , j) = Cell.read i j .fst z
    coefficient : Full.A (n + m) .fst → AbGroupHom Carrier Scalars
    coefficient z = compGroupHom (GroupEquiv→GroupHom Chart.equivalence) (Interpolate.Construction.read I (value z))
    on-pair : ∀ i j z → coefficient z .fst (S.axis i ⊗ T.axis j) ≡ value z (i , j)
    on-pair i j z = cong (Interpolate.Construction.read I (value z) .fst) (Axis.on-pure (S.axis i) (T.axis j) i j (S.computes i) (T.computes j))
      ∙ Interpolate.Construction.on-basis I (value z) (i , j)
    multiplicative : ∀ x y → coefficient (Cup.product d e n m x y .fst .fst)
      ≡ Scalar.tensor (S.B.comparison .fst .fst x) (T.B.comparison .fst .fst y)
    multiplicative x y = GroupHom≡ (funExt (TestPairs.agree Scalars f g (λ i j → cong (f .fst) (realized i j)
      ∙ on-pair i j (Cup.product d e n m x y .fst .fst) ∙ Cell.product i j x y ∙ cong (g .fst) (sym (realized i j)))))
      where
      f = coefficient (Cup.product d e n m x y .fst .fst)
      g = Scalar.tensor (S.B.comparison .fst .fst x) (T.B.comparison .fst .fst y)
