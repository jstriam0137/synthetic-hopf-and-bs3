{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Algebra.MilnorPositiveGradedRows where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; zero; suc; predℕ; suc-predℕ; isSetℕ)
open import Cubical.Data.Nat.Order using (_<_; isProp≤; ≤-trans; ≤SumLeft; ¬-<-zero)
open import Cubical.Data.Bool using (false; true; _and_; not; false≢true; isSetBool)
open import Cubical.Data.Sigma using (_×_; Σ≡Prop; Σ-syntax)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.FinData.Base using (Fin)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; makeIsGroupHom)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
import HopfInvariantOne.Algebra.AugmentedTensorContraction as Coeff
import HopfInvariantOne.Algebra.MilnorBigraded as BG
import HopfInvariantOne.Algebra.MilnorNormalizationBasis as Norm
import HopfInvariantOne.Algebra.MilnorNormalized as MN
import HopfInvariantOne.Algebra.MilnorSlotExponentPresentation as Present
import HopfInvariantOne.Algebra.MilnorMultidegreeBasis as Mixed
import HopfInvariantOne.Algebra.MayBinaryRectangleNormalization as Erase
import HopfInvariantOne.Algebra.MilnorAdmissibleExponents as Exp
import HopfInvariantOne.Algebra.TrimmedMilnorDigits as Dig
import HopfInvariantOne.Algebra.MayTensorWeight as Weight
import HopfInvariantOne.Algebra.PolynomialSelectorIntersection as Meet
import HopfInvariantOne.Algebra.PolynomialSubsetBasis as Basis
import HopfInvariantOne.Algebra.DirectSumEquivalences as Reindex
import HopfInvariantOne.Algebra.DirectSumSelection as DS
open import HopfInvariantOne.Algebra.BooleanReflection using (and-left; and-right)

module At (n d : ℕ) where
  module P = Present.At n
  module N = Norm.Equivalence n
  module I = Meet.Construction P.W.Variable (Norm.normalMonomial n) (P.G.G.in-degree d)
  module B = Basis.Construction P.W.Variable I.both
  slot-degree : P.DigitsBySlot → Fin n → ℕ
  slot-degree r s = Exp.degree 0 (r s .fst)
  positive : P.DigitsBySlot → Type₀
  positive r = (s : Fin n) → 0 < slot-degree r s
  Conditions : P.DigitsBySlot → Type₀
  Conditions r = positive r × (Weight.sumFin n (slot-degree r) ≡ d)
  Rows = Σ P.DigitsBySlot Conditions
  private
    nonempty-positive : (a : ℕ) (xs : List ℕ) → Exp.Trimmed (a ∷ xs) → 0 < Exp.degree 0 (a ∷ xs)
    nonempty-positive a xs trim = subst (0 <_) (sym (Exp.degree-word v)) (≤-trans (word .snd .fst .fst) ≤SumLeft)
      where
      v = a ∷ xs
      word = Iso.fun (Exp.InDegree.iso (Exp.degree 0 v)) (v , trim , refl)
    other : (s t : Fin n) (z : ℕ → ℕ) (xs : List ℕ) → ¬ (s ≡ t) → Norm.emptySlot n s (P.make (λ j → t , z j) xs) ≡ true
    other s t z [] ne = Erase.emptySlot-unit n s
    other s t z (u ∷ us) ne = Erase.emptySlot-product n s _ _ ∙ cong₂ _and_
      (Erase.Construction.emptySlot-power-other n 0 0 s t (z 0) u ne) (other s t (λ j → z (suc j)) us ne)
    empty-row : ∀ r s → r s .fst ≡ [] → Norm.emptySlot n s (P.encode r) ≡ true
    empty-row r s emptyRow = Erase.Construction.emptySlot-productFin n 0 0 s n _
      ∙ Erase.allFin-single n s true _
        (cong (λ xs → Norm.emptySlot n s (P.make (λ j → s , j) xs)) emptyRow ∙ Erase.emptySlot-unit n s)
        (λ t ne → other s t (λ j → j) (r t .fst) (λ e → ne (sym e)))
    selected-positive : ∀ r → Norm.normalMonomial n (P.encode r) ≡ true → positive r
    selected-positive r normal s = as-positive (r s .fst) (r s .snd) refl
      where
      as-positive : (xs : List ℕ) → Exp.Trimmed xs → r s .fst ≡ xs → 0 < Exp.degree 0 xs
      as-positive [] trim eq = Empty.rec (false≢true
        (sym (cong not (empty-row r s eq)) ∙ Norm.all-sound n _ normal s))
      as-positive (a ∷ xs) trim eq = nonempty-positive a xs trim
    positive-selected : ∀ r → positive r → Norm.normalMonomial n (P.encode r) ≡ true
    positive-selected r pos = Norm.normal-monomial n (P.encode r) (M.normalized words)
      where
      module M = Mixed.At n (λ s → predℕ (slot-degree r s))
      words : M.Rows
      words s = r s .fst , r s .snd , suc-predℕ (slot-degree r s) (λ eq → ¬-<-zero (subst (0 <_) eq (pos s)))
    requirements : ∀ r → isProp (Conditions r)
    requirements r = isProp× (isPropΠ (λ _ → isProp≤)) (isSetℕ _ _)

  labels : Iso Rows B.D.Index
  Iso.fun labels (r , pos , deg) = P.encode r , cong₂ _and_ (positive-selected r pos)
    (P.G.G.in-degree-complete d (P.encode r) (P.internal-degree r ∙ deg))
  Iso.inv labels (m , e) = P.decode m , selected-positive (P.decode m)
    (cong (Norm.normalMonomial n) (Iso.sec P.presentation m) ∙ and-left _ _ e) ,
    sym (P.internal-degree (P.decode m)) ∙ cong P.G.G.degree (Iso.sec P.presentation m) ∙ P.G.G.in-degree-sound d m (and-right _ _ e)
  Iso.sec labels (m , e) = Σ≡Prop (λ _ → isSetBool _ _) (Iso.sec P.presentation m)
  Iso.ret labels (r , e) = Σ≡Prop requirements (Iso.ret P.presentation r)
  private
    module Change = Reindex.Reindex Rows B.D.Index (isoToEquiv labels) Coeff.Scalars
    to : AbGroupHom I.Both.Group (BG.N d n)
    to .fst x = N.fromBasis .fst (I.to-left .fst x) , I.to-right .fst x .snd
    to .snd = makeIsGroupHom λ _ _ → kerGroup≡ (BG.discard d n) (kerGroup≡ (MN.Normalized.tests n) refl)
    from : AbGroupHom (BG.N d n) I.Both.Group
    from .fst x = I.intersect (N.toBasis .fst (x .fst)) (x .snd)
    from .snd = makeIsGroupHom λ _ _ → kerGroup≡ I.Both.discard refl
    native : AbGroupEquiv I.Both.Group (BG.N d n)
    native .fst = isoToEquiv (iso (to .fst) (from .fst)
      (λ _ → kerGroup≡ (BG.discard d n) (kerGroup≡ (MN.Normalized.tests n) refl))
      (λ _ → kerGroup≡ I.Both.discard refl))
    native .snd = to .snd
  module Free = DS.Construction Rows (λ _ → Coeff.Scalars)
  basis : AbGroupEquiv Free.Total (BG.N d n)
  basis = compGroupEquiv Change.equivalence (compGroupEquiv B.equivalence native)
  representative : ∀ r → basis .fst .fst (Free.basis r .fst true) .fst .fst ≡ B.P.monomial-value (P.encode (r .fst))
  representative r = B.on-basis (Iso.fun labels r)
