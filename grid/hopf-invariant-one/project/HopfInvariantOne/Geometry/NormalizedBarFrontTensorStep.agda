{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.NormalizedBarFrontTensorStep where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.Hom using (HomAbGroup)
open import Cubical.Algebra.AbGroup.TensorProduct using (_⊗_; _⨂_; ⊗DistL+⊗; ⊗DistR+⊗; inducedHom⨂)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupHom≡; makeIsGroupHom; idGroupHom; compGroupHom; trivGroupHom)
import HopfInvariantOne.Algebra.PairedTensorEvaluation as E
import HopfInvariantOne.Comparison.TensorEquivalences as T
import HopfInvariantOne.Geometry.StableOperationGradedProduct as O
import HopfInvariantOne.Geometry.StableOperationCartanCoproduct as C
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.ActualOperationFreeBar as F
import HopfInvariantOne.Geometry.NativeGradedBarEvaluation as B
import HopfInvariantOne.Geometry.BarCoefficientPrefixLinearity as P
import HopfInvariantOne.Geometry.NormalizedBarFrontLetter as L

module At (range : G.Cutoffs) (p q g h : ℕ) where
  private
    W : ℕ → ℕ → AbGroup ℓ-zero
    W t n = F.In.B range t n
    module R = B.At range q using (Y; eval; module In)
    left : (i : ℕ) → AbGroupHom (O.Operations i) (HomAbGroup (W g p) (W (i + g) (suc p)))
    left zero = trivGroupHom
    left (suc a) = P.At.coefficients range a g p
    right : (j : ℕ) → AbGroupHom (O.Operations j) (HomAbGroup (R.Y h) (R.Y (h + j)))
    right j = R.In.action h j , makeIsGroupHom (λ u v → GroupHom≡ (funExt λ z → IsGroupHom.pres· (R.eval h j z .snd) u v))
  module Component (i j : ℕ) where
    Input = W g p ⨂ R.Y h
    Output = W (i + g) (suc p) ⨂ R.Y (h + j)
    private
      module M = E.At (O.Operations i) (O.Operations j) (W g p) (R.Y h) (W (i + g) (suc p)) (R.Y (h + j)) (left i) (right j)
    step : AbGroupHom (O.Operations (i + j) ⨂ Input) Output
    step = compGroupHom (inducedHom⨂ (C.At.coproduct i j) idGroupHom) M.pair
    -- This operates on arbitrary intermediate tensors, including a previous sum of cuts.
    after : (a : O.Operations (i + j) .fst) → AbGroupHom Input Output
    after a = compGroupHom ((_⊗_ {AGr = O.Operations (i + j)} {BGr = Input} a) , makeIsGroupHom (⊗DistR+⊗ {AGr = O.Operations (i + j)} {BGr = Input} a)) step
    module Pure (x : W g p .fst) (z : R.Y h .fst) where
      private
        module Front = L.In.Step range p q g h x z using (reduced-prefix; module InDegree)
        module D = Front.InDegree i j using (letter; cut)
        tail : Input .fst
        tail = _⊗_ {AGr = W g p} {BGr = R.Y h} x z
        word : AbGroupHom (O.Operations i ⨂ O.Operations j) Output
        word = compGroupHom ((λ u → _⊗_ {AGr = O.Operations i ⨂ O.Operations j} {BGr = Input} u tail) , makeIsGroupHom (λ u v → ⊗DistL+⊗ {AGr = O.Operations i ⨂ O.Operations j} {BGr = Input} u v tail)) M.pair
        axis : (k : ℕ) (v : O.Operations k .fst) → left k .fst v .fst x ≡ Front.reduced-prefix k .fst v
        axis zero v = refl
        axis (suc k) v = refl
      computes : (a : O.Operations (i + j) .fst) → after a .fst (x ⊗ z) ≡ D.cut .fst a
      computes a = T.hom-ext word D.letter (λ u v → M.pure u v x z ∙ cong (λ w → _⊗_ {AGr = W (i + g) (suc p)} {BGr = R.Y (h + j)} w (R.eval h j z .fst v)) (axis i u)) (C.At.coproduct i j .fst a)
