{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.StableLayerWordCoordinates where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels using (isProp×)
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; _+_; isSetℕ; inj-m+; +-comm)
open import Cubical.Data.Nat.Order using (splitℕ-≤; ≤SumLeft; _≤_; ≤-trans; <-irrefl)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.SumFin.Properties using (SumFin≃Fin)
open import Cubical.Data.FinSet.Base using (isFinOrd; isFinOrd→isFinSet)
open import Cubical.Data.FinSet.Properties using (EquivPresIsFinOrd; isFinOrd⊥; isFinSet→Discrete)
open import Cubical.Data.FinSet.Constructors using (isFinOrdΣ)
open import Cubical.Data.Sigma using (Σ≡Prop; ΣPathP)
open import Cubical.Data.Sum using (inl; inr)
import Cubical.Data.Empty as Empty
open import Cubical.Data.Bool using (true; false)
open import Cubical.Relation.Nullary using (yes; no; ¬_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.Pi using (ΠAbGroup)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
import HopfInvariantOne.Algebra.AdmissibleWords as W
import HopfInvariantOne.Algebra.AdemRewriting as Adem
import HopfInvariantOne.Algebra.AdmissibleEnumeration as Enum
import HopfInvariantOne.Algebra.FiniteDirectSumCoordinates as Bit
import HopfInvariantOne.Geometry.ShiftedStableAdmissibleBasis as Word
open import HopfInvariantOne.Geometry.FiniteProductCohomologyRange using (coordinate-inclusion; coordinate-at-self; coordinate-away)

module Offset (a r : ℕ) where
  private
    to : Word.Label a (a + r) → Adem.BasisWord r
    to (w , h , e) = w , h , inj-m+ {m = a} e
    back : Adem.BasisWord r → Word.Label a (a + r)
    back (w , h , e) = w , h , cong (a +_) e
  enumeration : isFinOrd (Word.Label a (a + r))
  enumeration = EquivPresIsFinOrd (isoToEquiv (iso back to
    (λ v → Σ≡Prop (λ w → isProp× (W.admissible-prop w) (isSetℕ _ _)) refl)
    (λ v → Σ≡Prop (λ w → isProp× (W.admissible-prop w) (isSetℕ _ _)) refl))) (Enum.InDegree.enumeration r)

order : (a d : ℕ) → isFinOrd (Word.Label a d)
order a d with splitℕ-≤ a d
... | inl (r , e) = subst (λ j → isFinOrd (Word.Label a j)) (+-comm a r ∙ e) (Offset.enumeration a r)
... | inr small = EquivPresIsFinOrd (isoToEquiv (iso (λ ()) below (λ v → Empty.rec (below v)) (λ ()))) isFinOrd⊥
  where
  below : Word.Label a d → Empty.⊥
  below (w , h , e) = <-irrefl (≤-trans small (subst (a ≤_) e (≤SumLeft {n = a} {k = W.degree w})))

module At (n : ℕ) (a : Fin n → ℕ) (d : ℕ) where
  Label = Σ (Fin n) (λ j → Word.Label (a j) d)
  enumeration : isFinOrd Label
  enumeration = isFinOrdΣ (Fin n) (n , invEquiv (SumFin≃Fin n)) _ (λ j → order (a j) d)
  finite = isFinOrd→isFinSet enumeration
  module B (j : Fin n) = Word.Words (a j) d
  module C (j : Fin n) = Bit.Canonical (Word.Label (a j) d) (isFinSet→Discrete (isFinOrd→isFinSet (order (a j) d))) Word.F₂
  module P (j : Fin n) where
    equiv = C.equivalence j (isFinOrd→isFinSet (order (a j) d))
  Model = ΠAbGroup B.Total
  V = ΠAbGroup {X = Label} (λ _ → Word.F₂)
  point : (j : Fin n) → Pointed₀
  point j = B.Total j .fst , AbGroupStr.0g (B.Total j .snd)
  single : Label → Model .fst
  single (j , w) = coordinate-inclusion point j .fst (B.basis j w .fst true)
  private
    flatten : Iso ((j : Fin n) → Word.Label (a j) d → Word.F₂ .fst) (V .fst)
    Iso.fun flatten f (j , w) = f j w
    Iso.inv flatten g j w = g (j , w)
    Iso.sec flatten _ = refl
    Iso.ret flatten _ = refl
  coordinates : AbGroupEquiv Model V
  coordinates .fst = compEquiv (equivΠCod (λ j → P.equiv j .fst)) (isoToEquiv flatten)
  coordinates .snd = makeIsGroupHom λ x y → funExt λ { (j , w) → cong (λ f → f w) (IsGroupHom.pres· (P.equiv j .snd) (x j) (y j)) }
  selected : ∀ i → coordinates .fst .fst (single i) i ≡ true
  selected (j , w) = cong (λ v → C.forward j .fst v w) (coordinate-at-self point j _) ∙ C.basis-diagonal j w true
  other : (i k : Label) → ¬ (i ≡ k) → coordinates .fst .fst (single i) k ≡ false
  other (j , w) (l , v) different with isFinSet→Discrete (isFinOrd→isFinSet (n , invEquiv (SumFin≃Fin n))) j l
  ... | no ne = cong (λ z → C.forward l .fst z v) (coordinate-away point j l ne _)
    ∙ cong (λ f → f v) (IsGroupHom.pres1 (C.forward l .snd))
  ... | yes e = J (λ l e → (v : Word.Label (a l) d) → ¬ ((j , w) ≡ (l , v)) →
    coordinates .fst .fst (single (j , w)) (l , v) ≡ false)
    (λ v ne → cong (λ z → C.forward j .fst z v) (coordinate-at-self point j _)
      ∙ C.basis-off-diagonal j w v (λ eq → ne (ΣPathP (refl , eq))) true) e v different
