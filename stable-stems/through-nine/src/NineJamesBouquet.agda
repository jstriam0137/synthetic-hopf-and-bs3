{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineJamesBouquet where

-- Package any initial interval of column equivalences, including the
-- last degree, as an embedding of the James comparison.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Functions.Embedding using (isEmbedding; isEquiv→isEmbedding)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.HITs.Bouquet.Base
import Cubical.HITs.SetTruncation as S
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; hLevelEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom≅coHomRed)
open import JamesRestriction using (U; V; module Extend)
open import PointedEmbedding using (based-embedding)
import BouquetComparison as B
import CohomologyEmbedding as C
import BouquetCohomology as BC

private
  forget : (X : Pointed₀) (A : AbGroup ℓ-zero) (n : ℕ) →
    S.∥ X →∙ EM∙ A (suc n) ∥₂ ≃ S.∥ (typ X → EM A (suc n)) ∥₂
  forget X A n = invEquiv (fst (coHom≅coHomRed n A X))

  set-map : {X Y : Type₀} (f : X → Y) → isEquiv f → S.∥ X ∥₂ ≃ S.∥ Y ∥₂
  set-map f e = isoToEquiv (S.setTruncIso (equivToIso (f , e)))

  constant-on : {X Z : Type₀} → isSet Z → (g : Bouquet X → Z) → (z : Bouquet X) → g base ≡ g z
  constant-on c g base = refl
  constant-on c g (loop x i) = isProp→PathP (λ j → c (g base) (g (loop x j))) refl refl i

module On (h : U → V) (A : AbGroup ℓ-zero) where
  module P = C.On (B.map h) A

  open BC.On h A using (Below; column)

  -- Level zero is independent of h. The spaces of indices do not
  -- need to be sets or even connected.
  private
    base-iso : Iso (Bouquet B.I₂ → EM A 0) (Bouquet U → EM A 0)
    Iso.fun base-iso = P.R 0
    Iso.inv base-iso g _ = g base
    Iso.sec base-iso g = funExt (constant-on (hLevelEM A 0) g)
    Iso.ret base-iso g = funExt (constant-on (hLevelEM A 0) g)

    module Degree (n : ℕ) where
      module M = B.On A n h
      input = compEquiv (set-map M.input M.inputs) (forget (Bouquet∙ B.I₂) A n)
      output = compEquiv (set-map M.output M.outputs) (forget (Bouquet∙ U) A n)

      natural : P.H (suc n) ∘ fst input ≡ fst output ∘ column n
      natural = funExt (S.elim (λ _ → S.isSetPathImplicit) λ t →
        cong S.∣_∣₂ (cong fst (M.square t)))

      iso-column : isEquiv (column n) → isEquiv (P.H (suc n))
      iso-column e = rCancelIsEquiv (P.H (suc n)) (fst input)
        (subst isEquiv (sym natural) (snd (compEquiv (column n , e) output))) (snd input)

  private
    all : (n : ℕ) → Below n → P.All (suc n)
    all zero e = isoToIsEquiv (S.setTruncIso base-iso) , Degree.iso-column 0 e
    all (suc n) (p , e) = all n p , Degree.iso-column (suc n) e

  abstract
    embedding : (n : ℕ) → Below n → isEmbedding (Extend.compare A n h)
    embedding n p = B.On.descend A n h
      (based-embedding base (B.map h) (EM∙ A (suc n))
        (isEquiv→isEmbedding (P.equivalence (suc n) (all n p))))
