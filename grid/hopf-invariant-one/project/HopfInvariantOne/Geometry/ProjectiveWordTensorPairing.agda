{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ProjectiveWordTensorPairing where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Bool using (Bool; _and_)
import Cubical.Data.FinData as F
import Cubical.Data.Vec as V
open import Cubical.Algebra.CommRing
import HopfInvariantOne.Algebra.MilnorPolynomial as M
import HopfInvariantOne.Algebra.MilnorCoassociativity as Natural
import HopfInvariantOne.Algebra.MilnorWordBlockSlots as Order
import HopfInvariantOne.Algebra.ProjectiveMilnorWordVariables as Vars
import HopfInvariantOne.Geometry.ProjectiveMilnorCoproductPairing as Joined
import HopfInvariantOne.Geometry.ProjectiveMilnorWordCoefficients as Geometry
import HopfInvariantOne.Geometry.MilnorSeparatedPolynomialTests as Separate

module Single (r n : ℕ) where
  module S = Separate.Single n
  module G = Geometry.At r using (observe; module InLength)
  module E = G.InLength n using (entries; module Seq; value)
  module A = CommRingStr (Vars.R n .snd)
  product : ∀ {m} (hs : Vars.Grade m) → S.test .fst (Joined.monomial hs) ≡ E.Seq.Q.product S.value hs
  product V.[] = IsCommRingHom.pres1 (S.test .snd)
  product (zero V.∷ hs) = IsCommRingHom.pres· (S.test .snd) (M.Single.ξ zero) (Joined.monomial hs)
    ∙ cong₂ A._·_ (IsCommRingHom.pres1 (S.test .snd) ∙ sym (S.W.word-zero (Order.clock n))) (product hs)
  product (suc h V.∷ hs) = IsCommRingHom.pres· (S.test .snd) (M.Single.ξ (suc h)) (Joined.monomial hs) ∙ cong (S.value (suc h) A.·_) (product hs)
  geometric : ∀ w hs → G.observe w hs ≡ Vars.At.coeff n w .fst (S.test .fst (Joined.monomial hs))
  geometric w hs = E.entries w hs ∙ cong (λ ws → Vars.At.coeff n w .fst (E.Seq.Q.product (E.value ws) hs)) (Order.Native.literal n)
    ∙ cong (Vars.At.coeff n w .fst) (sym (product hs))

module At (r p q : ℕ) where
  module B = Separate.At p q
  module G = Geometry.At r using (observe; module InLength)
  module E = G.InLength (p + q) using (module Seq; value; coproduct)
  module A = CommRingStr (Vars.R (p + q) .snd)
  module Nat = Natural.HomConvolution (Vars.R (p + q)) (Vars.two-zero (p + q)) B.Tensor.hom
  module Cg = Natural.ConvolutionCongruence (Vars.R (p + q)) (Vars.two-zero (p + q))
  map = B.Tensor.hom ∘cr M.coproduct
  private
    axis : ∀ h → map .fst (M.Single.ξ h) ≡ E.Seq.C.convolution (E.value B.outer) (E.value B.inner) h
    axis h = cong (B.Tensor.hom .fst) (M.coproduct-generator h) ∙ Nat.delta-image F.zero F.one h
      ∙ Cg.convolution-cong _ _ _ _ (B.Tensor.ξ-image F.zero) (B.Tensor.ξ-image F.one) h
    product : ∀ {m} (hs : Vars.Grade m) → map .fst (Joined.monomial hs) ≡ E.Seq.Q.product (E.Seq.C.convolution (E.value B.outer) (E.value B.inner)) hs
    product V.[] = IsCommRingHom.pres1 (map .snd)
    product (h V.∷ hs) = IsCommRingHom.pres· (map .snd) (M.Single.ξ h) (Joined.monomial hs) ∙ cong₂ A._·_ (axis h) (product hs)
  tensor-value : Vars.Grade p → Vars.Grade q → M.C² .fst → Bool
  tensor-value v u z = Vars.At.coeff (p + q) (v V.++ u) .fst (B.Tensor.hom .fst z)
  composite : ∀ v u hs → G.observe (v V.++ u) hs ≡ tensor-value v u (M.coproduct .fst (Joined.monomial hs))
  composite v u hs = E.coproduct (v V.++ u) hs B.outer B.inner (Order.Native.literal _ ∙ Order.clock-split p q)
    ∙ cong (Vars.At.coeff (p + q) (v V.++ u) .fst) (sym (product hs))
  private module R = CommRingStr (M.C² .snd)
  on-pure : ∀ {s t} v u (a : Vars.Grade (suc s)) (b : Vars.Grade (suc t)) →
    tensor-value v u (Separate.into F.zero .fst (Joined.monomial a) R.· Separate.into F.one .fst (Joined.monomial b))
    ≡ Geometry.At.observe s u a and Geometry.At.observe t v b
  on-pure {s} {t} v u a b = B.separable v u (Joined.monomial a) (Joined.monomial b)
    ∙ cong₂ _and_ (sym (Single.geometric s q u a)) (sym (Single.geometric t p v b))
