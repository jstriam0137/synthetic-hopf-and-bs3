{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SeventeenNine where

-- The first coordinate measures the parity of the octonionic
-- component one sphere below. The other three are suspension.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (secEq; retEq; invEq)
open import Cubical.Data.Sum as Sum using (_⊎_; inl; inr)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Data.Fin.Base using (fzero; fone; fzero≠fone)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import BinaryFlagChart using (Bit; Triple; Four)
open import SeventeenNineKernel using (X; E₉)
open import SeventeenNineOnto using (onto)
open import SeventeenNineLine using (z; killed; cases)
open import SeventeenNineReading using (bit; detects)
open import SeventeenTen using (twenty-seven-ten)
import ParityAndQuotient
open IsGroupHom

private
  module A = GroupStr (snd X)
  module B = GroupStr (snd Triple)
  abstract
    live : ¬ isInKer bit z
    live t = fzero≠fone (sym t ∙ detects)

    detect : (x : fst X) → isInKer E₉ x → isInKer bit x → x ≡ A.1g
    detect x q p = T.rec (A.is-set _ _) (Sum.rec (λ t → t)
      (λ t → Empty.rec (live (cong (fst bit) (sym t) ∙ p)))) (cases x q)

    bits : (b : fst Bit) → (b ≡ fzero) ⊎ (b ≡ fone)
    bits = ℤ/2-elim {A = λ b → (b ≡ fzero) ⊎ (b ≡ fone)} (inl refl) (inr refl)

  module Chart = ParityAndQuotient.At E₉ bit fone bits onto detect T.∣ z , killed , live ∣₁
    using (equiv; read)
  e = fst Chart.equiv

twenty-six-nine : GroupEquiv Four X
twenty-six-nine = compGroupEquiv (GroupEquivDirProd idGroupEquiv twenty-seven-ten)
  (invGroupEquiv Chart.equiv)

abstract
  whitehead : fst (fst twenty-six-nine) (fone , B.1g) ≡ z
  whitehead = cong (invEq e)
    (≡-× (sym detects) (pres1 (snd twenty-seven-ten) ∙ sym killed)) ∙ retEq e z

  coordinates : (b : fst Bit) (v : fst Triple) →
    fst Chart.read (fst (fst twenty-six-nine) (b , v)) ≡ (b , fst (fst twenty-seven-ten) v)
  coordinates b v = secEq e _

  suspension : (b : fst Bit) (v : fst Triple) →
    fst E₉ (fst (fst twenty-six-nine) (b , v)) ≡ fst (fst twenty-seven-ten) v
  suspension b v = cong snd (coordinates b v)
