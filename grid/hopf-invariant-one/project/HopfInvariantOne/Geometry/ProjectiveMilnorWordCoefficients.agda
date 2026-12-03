{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ProjectiveMilnorWordCoefficients where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; zero; discreteℕ)
open import Cubical.Data.Bool using (true; false; Bool)
import Cubical.Data.List as L
import Cubical.Data.Vec as V
open import Cubical.Relation.Nullary using (no; yes)
import HopfInvariantOne.Algebra.ProjectiveChronologicalPaths as Paths
import HopfInvariantOne.Algebra.ProjectiveMilnorDyadicSequence as Sequence
import HopfInvariantOne.Algebra.ProjectiveMilnorWordVariables as Vars
import HopfInvariantOne.Algebra.ProjectiveMilnorWeightedPaths as Weighted
import HopfInvariantOne.Algebra.ProjectiveCartanMaskParity as Mask
import HopfInvariantOne.Algebra.MilnorProjectiveScalars as RP
import HopfInvariantOne.Algebra.ProjectiveCartanFunctionals as F
import HopfInvariantOne.Geometry.ProjectiveLeadingWordRead as G
import HopfInvariantOne.Geometry.ProjectiveVectorProducts as P
import HopfInvariantOne.Geometry.ProjectiveMilnorTensorTests as Tensor
import HopfInvariantOne.Geometry.ProjectiveExternalCartanConvolution as Squares
import HopfInvariantOne.Geometry.TaggedExternalRead as R
open import HopfInvariantOne.Geometry.ProjectivePowerCoordinates using (Product)

open import HopfInvariantOne.Geometry.UniversalRawSquareObservation public using (word)
module At (r : ℕ) where
  X = Product r
  module Sq = F.At X using (square)
  module Op = G.At X (X → RP.X) (λ f → f) using (module On)
  module Vp = Op.On (P.axes r) using (value; single)
  term = P.On.actual X (P.axes r)
  private
    pre : ∀ {p} → V.Vec ℕ p → R.Read X → R.Read X
    pre V.[] ρ = ρ
    pre (a V.∷ w) ρ = Sq.square (pre w ρ) a
    applied : ∀ {p} (w : V.Vec ℕ p) ρ c → R.read X ρ (word X w c) ≡ R.read X (pre w ρ) c
    applied V.[] ρ c = refl
    applied (a V.∷ w) ρ c = applied w ρ (Squares.sq X a c)
    action : ∀ {p} (w : V.Vec ℕ p) ρ xs → Vp.value (pre w ρ) xs ≡ Paths.Boolean.run w (Vp.value ρ) xs
    action V.[] ρ xs = refl
    action (a V.∷ w) ρ xs = Vp.single (pre w ρ) a xs ∙ cong (Mask.step a xs) (funExt (action w ρ))
    marked : ∀ hs xs → Vp.value (Tensor.test r hs) xs ≡ Paths.Boolean.match xs hs
    marked hs xs with V.VecPath.discreteA→discreteVecA discreteℕ (suc r) xs hs
    ... | no ne = cong (R.read X (Tensor.test r hs)) (P.represents r xs) ∙ Tensor.other r hs xs ne
    ... | yes eq = cong (R.read X (Tensor.test r hs)) (P.represents r xs) ∙ cong (Tensor.At.raw r hs) eq ∙ Tensor.same r hs
  observe : ∀ {p} → V.Vec ℕ p → Vars.Grade (suc r) → Bool
  observe w hs = R.read X (Tensor.test r hs) (word X w (term (V.replicate 0)))
  geometric : ∀ {p} (w : V.Vec ℕ p) hs → observe w hs ≡ Paths.Boolean.run w (λ xs → Paths.Boolean.match xs hs) (V.replicate 0)
  geometric w hs = applied w (Tensor.test r hs) (term (V.replicate 0)) ∙ action w (Tensor.test r hs) (V.replicate 0)
    ∙ cong (λ f → Paths.Boolean.run w f (V.replicate 0)) (funExt (marked hs))

  module InLength (p : ℕ) where
    module Vn = Vars.At p using (coeff; geometric-coefficient)
    module Seq = Sequence.At (Vars.R p) (Vars.two-zero p) (Vars.Grade p) Vars.monomial using (module W; module Q; module C; reverse; actual-polynomial)
    time-slots = Seq.reverse (Weighted.list (Vars.slots p))
    value = Seq.W.wordValue
    polynomial : Vars.Grade (suc r) → Vars.R p .fst
    polynomial hs = Seq.Q.product (value time-slots) hs
    entries : ∀ (w : V.Vec ℕ p) hs → observe w hs ≡ Vn.coeff w .fst (polynomial hs)
    entries w hs = geometric w hs ∙ sym (Vn.geometric-coefficient w (V.replicate 0) hs)
      ∙ cong (Vn.coeff w .fst) (Seq.actual-polynomial (Weighted.list (Vars.slots p)) hs)

    coproduct : ∀ (w : V.Vec ℕ p) hs (u v : L.List (Vars.Grade p)) → time-slots ≡ u L.++ v →
      observe w hs ≡ Vn.coeff w .fst (Seq.Q.product (Seq.C.convolution (value u) (value v)) hs)
    coproduct w hs u v split = entries w hs ∙ cong (λ f → Vn.coeff w .fst (Seq.Q.product f hs))
      (cong value split ∙ funExt (Seq.W.append-value u v))
