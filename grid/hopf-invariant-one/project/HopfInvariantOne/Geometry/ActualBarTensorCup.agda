{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ActualBarTensorCup where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Bool using (Bool; _and_; true)
open import Cubical.Data.Sigma using (_×_)
import Cubical.Data.List as L
import Cubical.Data.Vec as V
open import Cubical.Algebra.CommRing using (CommRingStr)
open import Cubical.Algebra.CommRing.Instances.Bool using (BoolCR)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.TensorProduct
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupHom≡; compGroupHom; invGroupEquiv; GroupEquiv→GroupHom)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Algebra.MilnorBigraded as BG
import HopfInvariantOne.Algebra.MilnorFullCofaces as Full
import HopfInvariantOne.Algebra.MilnorNormalizedMultiplication as Cup
import HopfInvariantOne.Algebra.ScalarBasisRead as Scalar
import HopfInvariantOne.Algebra.TensorF2Bases as Tensor
import HopfInvariantOne.Algebra.TensorF2BasisComputation as Compute
import HopfInvariantOne.Algebra.TensorBasisAgreement as Agreement
import HopfInvariantOne.Geometry.StableMilnorBarCoordinates as A
import HopfInvariantOne.Geometry.StableNormalizedMilnorBarTerms as Term
import HopfInvariantOne.Geometry.StableNormalizedBarWordPairing as W
import HopfInvariantOne.Geometry.ActualBarWordSeparation as Words
import HopfInvariantOne.Geometry.GradedOperationWordFacesAndCup as Read
import HopfInvariantOne.Geometry.StableMilnorBarCupEvaluation as Split
import HopfInvariantOne.Geometry.StableMilnorCobarWordFaces as Test

tensor : ∀ {G H : AbGroup ℓ-zero} → AbGroupHom G Scalars → AbGroupHom H Scalars → AbGroupHom (G ⨂ H) Scalars
tensor {G} {H} f g = ⨂→AbGroup-elim-hom Scalars (λ z → f .fst (z .fst) and g .fst (z .snd))
  (λ a b c → cong (f .fst a and_) (IsGroupHom.pres· (g .snd) b c) ∙ R.·DistR+ _ _ _)
  (λ a b c → cong (_and g .fst c) (IsGroupHom.pres· (f .snd) a b) ∙ R.·DistL+ _ _ _)
  (cong₂ _and_ (IsGroupHom.pres1 (f .snd)) (IsGroupHom.pres1 (g .snd)))
  where module R = CommRingStr (BoolCR .snd)

module At (ss ts : L.List A.Slot) where
  a = L.length ss
  b = L.length ts
  I₁ = Words.Labels ss
  I₂ = Words.Labels ts
  I₁₂ = I₁ × I₂
  Pairs = A.Bar ss ⨂ A.Bar ts
  private
    l = Words.chart ss
    r = Words.chart ts
    module T = Tensor.Construction I₁ I₂ (A.Bar ss) (A.Bar ts) l r using (equivalence)
    module C = Compute.Construction I₁ I₂ (A.Bar ss) (A.Bar ts) l r using (on-pure)
    module E = Agreement.At.Bases I₁ I₂ (A.Bar ss) (A.Bar ts) (invGroupEquiv l) (invGroupEquiv r) using (agree; pair)
  module Pair (i : I₁) (j : I₂) where
    ws = Words.words ss i
    vs = Words.words ts j
    p = W.size ss ws
    q = W.size ts vs
    module B = Split.At.Product p q a b (W.blocks ss ws) (W.blocks ts vs) using (blocks)
    read = Test.At.Read.reader (p + q) (W.grade ss ws V.++ W.grade ts vs) B.blocks
  value : Full.C (a + b) .fst → I₁₂ → Bool
  value z (i , j) = Pair.read i j .fst z
  coefficient : Full.C (a + b) .fst → AbGroupHom Pairs Scalars
  coefficient z = compGroupHom (GroupEquiv→GroupHom T.equivalence) (Scalar.Construction.read I₁₂ (value z))
  private
    reads : ∀ i j z → coefficient z .fst (Words.axis ss i ⊗ Words.axis ts j) ≡ value z (i , j)
    reads i j z = cong (Scalar.Construction.read I₁₂ (value z) .fst) (C.on-pure (Words.axis ss i) (Words.axis ts j) i j (Words.computes ss i) (Words.computes ts j))
      ∙ Scalar.Construction.on-basis I₁₂ (value z) (i , j)
    realized : ∀ i j → E.pair i j ≡ (Words.axis ss i ⊗ Words.axis ts j)
    realized i j = cong₂ (_⊗_ {AGr = A.Bar ss} {BGr = A.Bar ts})
      (cong (invEq (l .fst)) (sym (Words.computes ss i)) ∙ retEq (l .fst) (Words.axis ss i))
      (cong (invEq (r .fst)) (sym (Words.computes ts j)) ∙ retEq (r .fst) (Words.axis ts j))
  module Homogeneous (d e : ℕ) (x : BG.N d a .fst) (y : BG.N e b .fst) where
    private module L₁ = Term.At ss using (module P; comparison)
    private module L₂ = Term.At ts using (module P; comparison)
    left = L₁.comparison .fst .fst (L₁.P.B.Selected.project .fst (x .fst .fst))
    right = L₂.comparison .fst .fst (L₂.P.B.Selected.project .fst (y .fst .fst))
    combined = Cup.product a b (x .fst) (y .fst) .fst
    multiplicative : coefficient combined ≡ tensor left right
    multiplicative = GroupHom≡ (funExt (E.agree Scalars (coefficient combined) (tensor left right) axes))
      where
      axes : ∀ i j → coefficient combined .fst (E.pair i j) ≡ tensor left right .fst (E.pair i j)
      axes i j = cong (coefficient combined .fst) (realized i j) ∙ reads i j combined
        ∙ Read.Multiplication.cup ss ts (Pair.ws i j) (Pair.vs i j) d e x y ∙ cong (tensor left right .fst) (sym (realized i j))
