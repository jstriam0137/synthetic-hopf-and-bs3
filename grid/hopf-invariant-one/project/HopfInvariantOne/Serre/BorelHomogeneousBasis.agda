{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Serre.BorelHomogeneousBasis where

-- Every integer bidegree group has the literal direct-sum basis on
-- exactly its tensor words in that bidegree.  Its forward map has the
-- prescribed underlying generator; it is not a rank comparison.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma
open import Cubical.Data.Int using (discreteℤ; isSetℤ)
open import Cubical.Data.Bool using (Bool; true; false; isSetBool; false≢true)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Relation.Nullary
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import Cubical.Algebra.DirectSum.DirectSumHIT.Base as DS
import HopfInvariantOne.Algebra.DirectSumSubsetBasis as Subset
import HopfInvariantOne.Algebra.DirectSumEquivalences as Reindex
import HopfInvariantOne.Serre.BorelTensorBasis as B
open import HopfInvariantOne.Serre.BorelGrading using (Grading)
open import HopfInvariantOne.Comparison.SpectralSequence using (Bidegree)

discrete : Discrete Bidegree
discrete = discreteΣ discreteℤ (λ _ → discreteℤ)
isSetBi = isSet× isSetℤ isSetℤ

module At {A : AbGroup ℓ-zero} (G : Grading A) (twice : ∀ x → AbGroupStr._+_ (A .snd) x x ≡ AbGroupStr.0g (A .snd)) (c : Bidegree) where
  module T = Grading G
  module Span = T.In c
  module Slice = Span.Slice twice
  module Ag = AbGroupStr (A .snd)
  choose : ∀ i → Bool
  choose i with discrete (T.degree i) c
  ... | yes p = true
  ... | no ne = false
  sound : ∀ i → choose i ≡ true → T.degree i ≡ c
  sound i with discrete (T.degree i) c
  ... | yes p = λ _ → p
  ... | no ne = λ bad → Empty.rec (false≢true bad)
  complete : ∀ i → T.degree i ≡ c → choose i ≡ true
  complete i with discrete (T.degree i) c
  ... | yes p = λ _ → refl
  ... | no ne = λ p → Empty.rec (ne p)
  module S = Subset.Construction T.Ix B.S choose
  private
    toAmbient : AbGroupHom S.Basis.Total A
    toAmbient = compGroupHom S.inclusion (GroupEquiv→GroupHom (invGroupEquiv T.equiv))
    extract : AbGroupHom A S.Basis.Total
    extract = compGroupHom (GroupEquiv→GroupHom T.equiv) S.extract
    compute : ∀ j → toAmbient .fst (S.Basis.basis j .fst true) ≡ T.elem (j .fst)
    compute j = cong (invEq (T.equiv .fst)) (sym (T.computes (j .fst))) ∙ retEq (T.equiv .fst) (T.elem (j .fst))
    from-basis : ∀ x → Span.Supports (toAmbient .fst x)
    from-basis = DS.DS-Ind-Prop.f S.Index S.Basis.Carrier S.Basis.structure _ (λ _ → PT.squash₁)
      (subst Span.Supports (sym (IsGroupHom.pres1 (toAmbient .snd))) Span.zero-term')
      (λ { j false → subst Span.Supports (sym (cong (toAmbient .fst) (DS.base-neutral j) ∙ IsGroupHom.pres1 (toAmbient .snd))) Span.zero-term'
         ; j true → subst Span.Supports (sym (compute j)) (Span.one (j .fst) (sound (j .fst) (j .snd))) })
      (λ {x} {y} px py → subst Span.Supports (sym (IsGroupHom.pres· (toAmbient .snd) x y)) (Span.join px py))
    incl : AbGroupHom S.Basis.Total Slice.group
    incl .fst x = toAmbient .fst x , from-basis x
    incl .snd = makeIsGroupHom (λ x y → Σ≡Prop (λ _ → PT.squash₁) (IsGroupHom.pres· (toAmbient .snd) x y))
    read : AbGroupHom Slice.group S.Basis.Total
    read = compGroupHom Slice.include extract
    round : ∀ x → read .fst (incl .fst x) ≡ x
    round x = cong (S.extract .fst) (secEq (T.equiv .fst) (S.inclusion .fst x)) ∙ S.extract-inclusion x
    back : ∀ (x : A .fst) → Span.Generated x → toAmbient .fst (extract .fst x) ≡ x
    back _ Span.zero-term = cong (toAmbient .fst) (IsGroupHom.pres1 (extract .snd)) ∙ IsGroupHom.pres1 (toAmbient .snd)
    back _ (Span.atom i selected) = cong (toAmbient .fst) (cong (S.extract .fst) (T.computes i)
      ∙ S.extract-included i (complete i selected) true) ∙ compute (i , complete i selected)
    back _ (Span.add {x} {y} hx hy) = IsGroupHom.pres· (compGroupHom extract toAmbient .snd) x y
      ∙ cong₂ Ag._+_ (back x hx) (back y hy)
    unround : ∀ z → incl .fst (read .fst z) ≡ z
    unround (x , hx) = Σ≡Prop (λ _ → PT.squash₁) (PT.rec (Ag.is-set _ _) (back x) hx)
    reflected : AbGroupEquiv S.Basis.Total Slice.group
    reflected = isoToEquiv (iso (incl .fst) (read .fst) unround round) , incl .snd
  Index = Σ[ i ∈ T.Ix ] T.degree i ≡ c
  indices : Index ≃ S.Index
  indices = isoToEquiv (iso (λ p → p .fst , complete (p .fst) (p .snd)) (λ p → p .fst , sound (p .fst) (p .snd))
    (λ _ → Σ≡Prop (λ _ → isSetBool _ _) refl) (λ _ → Σ≡Prop (λ _ → isSetBi _ _) refl))
  private module R = Reindex.Reindex Index S.Index indices B.S
  equivalence : AbGroupEquiv (B.Free Index) Slice.group
  equivalence = compGroupEquiv R.equivalence reflected
  on-basis : ∀ j → equivalence .fst .fst (B.basis Index j .fst true) .fst ≡ T.elem (j .fst)
  on-basis j = compute (indices .fst j)
