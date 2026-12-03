{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.AdmissibleCutoff where

-- All strict variables with total cohomological degree at most D,
-- furnished with one explicitly enumerated finite ordinal.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Data.FinSet.Base using (isFinOrd)
open import Cubical.Data.FinSet.Properties using (EquivPresIsFinOrd)
open import Cubical.Data.FinSet.Constructors using (isFinOrdΣ)
open import Cubical.Relation.Nullary
open import Cubical.Relation.Nullary.DecidablePropositions using (DecProp→isFinOrd)
open import Cubical.Data.SumFin.Properties using (FinData≃SumFin)
import Cubical.Data.FinData.Base as F
open import HopfInvariantOne.Algebra.AdmissibleWords hiding (module At)
import HopfInvariantOne.Algebra.AdmissibleEnumeration as Finite

module At (n D : ℕ) where
  cost : Strict n → ℕ
  cost v = n + degree (v .fst)
  Actual : Type₀
  Actual = Σ[ v ∈ Strict n ] cost v ≤ D
  Valid : Word → Type₀
  Valid w = Admissible w × (excess w < n) × (n + degree w ≤ D)
  valid-prop : ∀ w → isProp (Valid w)
  valid-prop w = isProp× (admissible-prop w) (isProp× isProp≤ isProp≤)
  decide : ∀ w → Dec (Valid w)
  decide w with Finite.dec-admissible w | <Dec (excess w) n | ≤Dec (n + degree w) D
  ... | yes a | yes b | yes c = yes (a , b , c)
  ... | no a | _ | _ = no λ p → a (p .fst)
  ... | _ | no b | _ = no λ p → b (p .snd .fst)
  ... | _ | _ | no c = no λ p → c (p .snd .snd)
  read : Finite.Codes D D → Word
  read = Finite.read-code D D
  Code : Type₀
  Code = Σ[ c ∈ Finite.Codes D D ] Valid (read c)
  finite-code : isFinOrd Code
  finite-code = isFinOrdΣ _ (Finite.finite-codes D D) _ (λ c → DecProp→isFinOrd
     ((Valid (read c) , valid-prop (read c)) , decide (read c)))
  fromCode : Code → Actual
  fromCode (c , a , b , bound) = (read c , a , b) , bound
  repr : (v : Actual) → Σ[ c ∈ Finite.Codes D D ] read c ≡ v .fst .fst
  repr ((w , a , strict) , bound) = Finite.write-code D D w
    (≤-trans (Finite.length-bounded w a) deg) deg
    where deg = ≤-trans (≤SumRight {n = degree w} {k = n}) bound
  toCode : Actual → Code
  toCode v@((w , a , strict) , bound) = repr v .fst , subst Valid (sym (repr v .snd)) (a , strict , bound)
  code-iso : Iso Code Actual
  Iso.fun code-iso = fromCode
  Iso.inv code-iso = toCode
  Iso.sec code-iso v = Σ≡Prop (λ _ → isProp≤) (strict-ext (repr v .snd))
  Iso.ret code-iso (c , h) = Σ≡Prop (λ z → valid-prop (read z))
    (Finite.code-injective D D _ c (repr (fromCode (c , h)) .snd))
  enumeration : isFinOrd Actual
  enumeration = EquivPresIsFinOrd (isoToEquiv code-iso) finite-code
  size = enumeration .fst
  indices : F.Fin size ≃ Actual
  indices = invEquiv (compEquiv (enumeration .snd) (invEquiv FinData≃SumFin))
  label : F.Fin size → Strict n
  label i = indices .fst i .fst
  injective : ∀ i j → label i ≡ label j → i ≡ j
  injective i j p = sym (retEq indices i)
    ∙ cong (invEq indices) (Σ≡Prop (λ _ → isProp≤) p) ∙ retEq indices j
