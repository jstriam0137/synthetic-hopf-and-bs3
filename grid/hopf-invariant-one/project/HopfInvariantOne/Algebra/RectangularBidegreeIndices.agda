{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.RectangularBidegreeIndices where

-- At internal degree d, a single d×d rectangle contains every
-- normalized Milnor monomial in every arity. The exact May-weight
-- and internal-degree restrictions give an explicit equivalence of
-- selected words with literal monomials carrying those properties.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.HLevels using (isProp×)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Nat.Properties using (discreteℕ; isSetℕ)
open import Cubical.Data.Nat.Order using (≤-reflexive)
open import Cubical.Data.Bool.Base using (Bool; true; false; _and_; Dec→Bool)
open import Cubical.Data.Bool.Properties using (false≢true; isSetBool)
open import Cubical.Data.Sigma using (_×_; Σ≡Prop)
open import Cubical.Relation.Nullary using (Dec; yes; no)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC
import HopfInvariantOne.Algebra.BooleanReflection as Reflection
import HopfInvariantOne.Algebra.DirectSumEquivalences as Reindex
import HopfInvariantOne.Algebra.DirectSumSubsetBasis as Subset
import HopfInvariantOne.Algebra.DirectSumSelection as DS
import HopfInvariantOne.Algebra.MayBinaryRectangleDegree as Degree
import HopfInvariantOne.Algebra.MayTensorWeight as May
import HopfInvariantOne.Algebra.MilnorInternalGrading as Internal
import HopfInvariantOne.Algebra.MilnorNormalized as MN
import HopfInvariantOne.Algebra.MilnorNormalizationBasis as Normal
import HopfInvariantOne.Algebra.RectangularMilnorWords as Words

private
  decision-true : {A : Type₀} → (d : Dec A) → A → Dec→Bool d ≡ true
  decision-true (yes _) a = refl
  decision-true (no f) a = Empty.rec (f a)
  decide : {A : Type₀} → (d : Dec A) → Dec→Bool d ≡ true → A
  decide (yes a) p = a
  decide (no f) p = Empty.rec (false≢true p)

tag : (d w : ℕ) → ℕ → ℕ → Bool
tag d w e a = Dec→Bool (discreteℕ e d) and Dec→Bool (discreteℕ a w)

tag-sound : (d w e a : ℕ) → tag d w e a ≡ true → (e ≡ d) × (a ≡ w)
tag-sound d w e a p = decide (discreteℕ e d) (Reflection.and-left _ _ p) ,
  decide (discreteℕ a w) (Reflection.and-right _ _ p)

tag-complete : (d w e a : ℕ) → e ≡ d → a ≡ w → tag d w e a ≡ true
tag-complete d w e a eq wt = cong₂ _and_ (decision-true (discreteℕ e d) eq) (decision-true (discreteℕ a w) wt)

module Construction (d w q : ℕ) where
  private
    module W = Words.Construction.At d d q
    Word = Words.Construction.N.Word d d q
    weight = May.Construction.weight q
    degree = Internal.At.G.degree q
    normal : Normal.At.P.Monomial q → Type₀
    normal = λ m → MN.Normalized q (Normal.At.P.monomial-value q m)

  keep : Word → Bool
  keep v = tag d w (degree (W.encode v)) (weight (W.encode v))
  WordIndex : Type₀
  WordIndex = Σ[ v ∈ Word ] keep v ≡ true

  Properties : Normal.At.P.Monomial q → Type₀
  Properties m = normal m × (degree m ≡ d) × (weight m ≡ w)
  properties-prop : (m : Normal.At.P.Monomial q) → isProp (Properties m)
  properties-prop m = isProp× (MN.Normalized.isPropNormalized q (Normal.At.P.monomial-value q m))
    (isProp× (isSetℕ _ _) (isSetℕ _ _))

  Index : Type₀
  Index = Σ[ m ∈ Normal.At.P.Monomial q ] Properties m

  encode : WordIndex → Index
  encode (v , chosen) = W.encode v , W.encode-normalized v , tag-sound d w (degree (W.encode v)) (weight (W.encode v)) chosen

  private
    bounded : Index → W.Encoded
    bounded (m , norm , deg , wt) = m , Degree.Bounds.bounded-at-degree q d m (≤-reflexive deg) , norm
    decode-word : Index → Word
    decode-word x = invEq W.equivalence (bounded x)
    decode-image : (x : Index) → W.encode (decode-word x) ≡ x .fst
    decode-image x = cong fst (secEq W.equivalence (bounded x))

  decode : Index → WordIndex
  decode x = decode-word x , tag-complete d w (degree (W.encode (decode-word x))) (weight (W.encode (decode-word x)))
    (cong degree (decode-image x) ∙ x .snd .snd .fst) (cong weight (decode-image x) ∙ x .snd .snd .snd)

  equivalence : WordIndex ≃ Index
  equivalence = isoToEquiv (iso encode decode
    (λ x → Σ≡Prop properties-prop (decode-image x))
    (λ x → Σ≡Prop (λ _ → isSetBool _ _) (W.encode-injective (decode-word (encode x)) (x .fst) (decode-image (encode x)))))

  module Selected = Subset.Construction Word AC.Scalars keep
  module WordsDS = DS.Construction Index (λ _ → AC.Scalars)

  -- A cochain-level equivalence with the genuine bounded-free basis;
  -- this is independent of the Milnor quotient differential.
  cochain-basis : AbGroupEquiv Selected.Selected.Group WordsDS.Total
  cochain-basis = compGroupEquiv (invGroupEquiv Selected.equivalence)
    (Reindex.Reindex.equivalence WordIndex Index equivalence AC.Scalars)

  on-word : (v : WordIndex) → cochain-basis .fst .fst (Selected.toSubset .fst (Selected.Basis.basis v .fst true))
    ≡ WordsDS.basis (encode v) .fst true
  on-word v = cong (Reindex.Reindex.forward WordIndex Index equivalence AC.Scalars .fst)
    (retEq (Selected.equivalence .fst) (Selected.Basis.basis v .fst true))
