{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Algebra.MilnorSingleSlotProductIndex where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; _+_; +-zero)
import Cubical.Data.FinData.Base as F
import Cubical.HITs.FreeComMonoids.Base as FC
import HopfInvariantOne.Algebra.MilnorAdmissibleExponents as E
import HopfInvariantOne.Algebra.MilnorProjectiveMonomialShapes as S
import HopfInvariantOne.Algebra.MilnorFullCofaces as Full

private module M = S.At 1 using (module P; module B; module R)
Index : ℕ → Type₀
Index = E.InDegree.Exponents
rows : {d : ℕ} → Index d → M.P.DigitsBySlot
rows r s = r .fst , r .snd .fst
encode : {d : ℕ} → Index d → M.P.M.Monomial
encode r = M.P.encode (rows r)
native : {d : ℕ} → Index d → Full.C 1 .fst
native r = M.B.monomial-value (encode r)
weight : {d : ℕ} (r : Index d) → M.P.G.G.degree (encode r) ≡ d
weight r = M.P.internal-degree (rows r) ∙ +-zero _ ∙ r .snd .snd

module Decode (m : M.P.M.Monomial) where
  private ds = M.P.decode m
  digits = ds F.zero
  degree : E.degree 0 (digits .fst) ≡ M.P.G.G.degree m
  degree = sym (+-zero _) ∙ sym (M.P.internal-degree ds) ∙ cong M.P.G.G.degree (Iso.sec M.P.presentation m)
  index : {d : ℕ} → M.P.G.G.degree m ≡ d → Index d
  index p = digits .fst , digits .snd , degree ∙ p
  reconstruct : {d : ℕ} (p : M.P.G.G.degree m ≡ d) → encode (index p) ≡ m
  reconstruct p = cong M.P.encode same ∙ Iso.sec M.P.presentation m
    where
    same : rows (index p) ≡ ds
    same = funExt λ { F.zero → refl ; (F.suc ()) }

module At {i j : ℕ} (r : Index i) (s : Index j) where
  private
    monomial = encode r FC.· encode s
    homogeneous : M.P.G.G.degree monomial ≡ i + j
    homogeneous = cong₂ _+_ (weight r) (weight s)
  product : Index (i + j)
  product = Decode.index monomial homogeneous
  represents : native product ≡ M.R._·_ (native r) (native s)
  represents = cong M.B.monomial-value (Decode.reconstruct monomial homogeneous)
