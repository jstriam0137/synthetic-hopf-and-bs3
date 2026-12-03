{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Serre.BorelAdmissibleCoverage where

-- The same finite list used by the binary simple system contains
-- exactly once *every* upper polynomial variable of degree at most
-- D+1 (and may include additional variables of higher degree).
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
import Cubical.Data.FinData.Base as F
import Cubical.Data.FinData.Properties as FP
import HopfInvariantOne.Algebra.AdmissibleWords as W
import HopfInvariantOne.Serre.BorelAdmissibleFactors as Factors
import HopfInvariantOne.Algebra.AdmissibleSimpleSystem as Simple
open import HopfInvariantOne.Algebra.CubicFrobenius using (twoPower)
open import HopfInvariantOne.Algebra.MayBinaryRectangleDegree using (twoPower-positive; degree-below-power)

upper : ∀ n → W.Limited n → W.Strict (suc n)
upper n (w , a , e) = w , a , suc-≤-suc e
limited-word : ∀ n → W.Strict (suc n) → W.Limited n
limited-word n (w , a , e) = w , a , pred-≤-pred e

module At (k D : ℕ) where
  private module A = Factors.At k D using (n; module S; module B; count; index; label; offset)
  open A using (n; count; offset)
  private module T = W.At n zero-<suc using (decode; encode; encode-decode; encoded-degree)
  variable-cost : W.Strict (suc n) → ℕ
  variable-cost v = suc n + W.degree (v .fst)
  variable-at : F.Fin count → W.Strict (suc n)
  variable-at i = upper n (A.label i)
  cost-at : ∀ i → variable-cost (variable-at i) ≡ suc (suc (offset i))
  cost-at i = refl
  distinct : ∀ i j → variable-at i ≡ variable-at j → i ≡ j
  distinct i j p = sym (secEq A.index i) ∙ cong (A.index .fst)
    (A.S.word-injective _ _ (W.limited-ext (cong fst p))) ∙ secEq A.index j
  covers : ∀ v → variable-cost v ≤ suc D → Σ[ i ∈ F.Fin count ] variable-at i ≡ v
  covers v p = A.index .fst (i , j) , W.strict-ext (cong (λ h → A.S.word h .fst) (retEq A.index (i , j))
    ∙ cong (λ h → T.encode h .fst) (ΣPathP (label-i , FP.toFromId' D r smaller)) ∙ cong fst (T.encode-decode l))
    where
    l = limited-word n v
    w = T.decode l .fst
    r = T.decode l .snd
    cost = A.B.C.cost w
    power-cost : twoPower r · cost ≡ n + W.degree (l .fst)
    power-cost = cong (_· cost) (Simple.twoPower-standard r) ∙ sym (T.encoded-degree w r)
      ∙ cong (λ z → n + W.degree (z .fst)) (T.encode-decode l)
    bounded : twoPower r · cost ≤ D
    bounded = subst (_≤ D) (sym power-cost) (pred-≤-pred p)
    cheap : cost ≤ D
    cheap = ≤-trans (subst (_≤ twoPower r · cost) (·-identityˡ cost) (≤-·ʳ {k = cost} (twoPower-positive r))) bounded
    smaller : r < D
    smaller = <≤-trans (degree-below-power r) (≤-trans (subst (_≤ twoPower r · cost) (·-identityʳ (twoPower r))
      (≤-·ˡ {k = twoPower r} (zero-<suc {n = k + W.degree (w .fst)}))) bounded)
    i = invEq A.B.C.indices (w , cheap)
    j = FP.fromℕ' D r smaller
    label-i = cong fst (secEq A.B.C.indices (w , cheap))
