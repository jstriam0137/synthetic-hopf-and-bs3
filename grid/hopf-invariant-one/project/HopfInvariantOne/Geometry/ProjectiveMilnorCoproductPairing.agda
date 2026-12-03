{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ProjectiveMilnorCoproductPairing where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Bool using (true; false)
import Cubical.Data.Vec as V
import Cubical.Data.List as L
import Cubical.Data.FinData as Fin
open import Cubical.Data.Vec.OperationsNat using (+n-vec-lid)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.CommRing.Instances.Bool using (BoolCR)
import Cubical.Algebra.DirectSum.DirectSumHIT.Base as DS
import HopfInvariantOne.Algebra.MilnorPolynomial as M
import HopfInvariantOne.Algebra.MilnorCoassociativity as Natural
import HopfInvariantOne.Algebra.ProjectiveMilnorWordVariables as Vars
import HopfInvariantOne.Geometry.ProjectiveMilnorWordCoefficients as Geom

private module P = CommRingStr (M.MilnorRing .snd)
monomial : ∀ {n} → Vars.Grade n → M.MilnorRing .fst
monomial V.[] = P.1r
monomial (h V.∷ hs) = M.Single.ξ h P.· monomial hs

private
  restore : ∀ {A : Type₀} k (w : L.List A) → w ≡ L.take k w L.++ L.drop k w
  restore zero w = refl
  restore (suc k) L.[] = refl
  restore (suc k) (a L.∷ w) = cong (a L.∷_) (restore k w)

module At (r p : ℕ) where
  module E = Geom.At.InLength r p using (entries; coproduct; module Seq; module Vn; time-slots; value)
  module O = Geom.At r using (observe)
  R = Vars.R p
  module A = CommRingStr (R .snd)
  constant : CommRingHom BoolCR R
  constant .fst b = DS.base (V.replicate 0) b
  constant .snd = makeIsCommRingHom refl (λ b c → sym (DS.base-add (V.replicate 0) b c))
    (λ b c → cong (λ v → DS.base v (b Cubical.Data.Bool.and c)) (sym (+n-vec-lid (V.replicate 0))))

  module Cut (k : ℕ) where
    outer = L.take k E.time-slots
    inner = L.drop k E.time-slots
    slot : Fin.Fin 2 → L.List (Vars.Grade p)
    slot Fin.zero = outer
    slot (Fin.suc Fin.zero) = inner
    values : Fin.Fin 2 → ℕ → R .fst
    values s = E.value (slot s)
    module Tensor = M.SlotEvaluation R constant (Fin.Fin 2) values (λ s → E.Seq.W.word-zero (slot s))
    module Nat = Natural.HomConvolution R (Vars.two-zero p) Tensor.hom
    module Cong = Natural.ConvolutionCongruence R (Vars.two-zero p)
    paired = Tensor.hom ∘cr M.coproduct
    private
      on-generator : ∀ h → paired .fst (M.Single.ξ h) ≡ E.Seq.C.convolution (E.value outer) (E.value inner) h
      on-generator h = cong (Tensor.hom .fst) (M.coproduct-generator h) ∙ Nat.delta-image Fin.zero Fin.one h
        ∙ Cong.convolution-cong _ _ _ _ (Tensor.ξ-image Fin.zero) (Tensor.ξ-image Fin.one) h
      on-product : ∀ {n} (hs : Vars.Grade n) → paired .fst (monomial hs) ≡ E.Seq.Q.product (E.Seq.C.convolution (E.value outer) (E.value inner)) hs
      on-product V.[] = IsCommRingHom.pres1 (paired .snd)
      on-product (h V.∷ hs) = IsCommRingHom.pres· (paired .snd) (M.Single.ξ h) (monomial hs) ∙ cong₂ A._·_ (on-generator h) (on-product hs)
    formula : (w : Vars.Grade p) (hs : Vars.Grade (suc r)) →
      O.observe w hs ≡ E.Vn.coeff w .fst (Tensor.hom .fst (M.coproduct .fst (monomial hs)))
    formula w hs = E.coproduct w hs outer inner (restore k E.time-slots) ∙ cong (E.Vn.coeff w .fst) (sym (on-product hs))
