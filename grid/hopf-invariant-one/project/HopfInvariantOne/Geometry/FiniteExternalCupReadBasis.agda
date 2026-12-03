{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteExternalCupReadBasis where

-- Kronecker evaluation by an ordinary cohomology basis verifies all
-- homotopy groups of the actual finite sum of external cup columns.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; zero; suc; _∸_; discreteℕ; isSetℕ; module PlusBis)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Data.Fin.Base using (fzero; fone)
import Cubical.Data.Empty as Empty
import Cubical.Data.FinData.Base as F
import Cubical.Data.FinData.Properties as FP
open import Cubical.Relation.Nullary using (Dec; yes; no; ¬_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.Pi using (ΠAbGroup)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom; compGroupHom; makeIsGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomGr; 0ₕ)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.FiniteExternalCupBinaryBasis as Binary
open PlusBis

private
  module Sum (G : AbGroup ℓ-zero) where
    module A = AbGroupStr (G .snd)
    total : ∀ n → (F.Fin n → G .fst) → G .fst
    total zero f = A.0g
    total (suc n) f = f F.zero A.+ total n (λ j → f (F.suc j))
    zeros : ∀ n f → ((j : F.Fin n) → f j ≡ A.0g) → total n f ≡ A.0g
    zeros zero f h = refl
    zeros (suc n) f h = cong₂ A._+_ (h F.zero) (zeros n _ λ j → h (F.suc j)) ∙ A.+IdL _
    only : ∀ {n} (j : F.Fin n) f → (∀ i → ¬ (i ≡ j) → f i ≡ A.0g) → total n f ≡ f j
    only {suc n} F.zero f off = cong (f F.zero A.+_) (zeros n _ λ i → off (F.suc i) FP.snotz) ∙ A.+IdR _
    only (F.suc j) f off = cong₂ A._+_ (off F.zero FP.znots) (only j _ λ i ne → off (F.suc i) (λ e → ne (FP.injSucFin e))) ∙ A.+IdL _

module At (Y : Type₀) (d n : ℕ) (p q : F.Fin n → ℕ) (degree : (i : F.Fin n) → p i +' q i ≡ d)
  (basis : (i : F.Fin n) → Y → EM ℤ/2 (q i)) where
  module B = Binary.At Y d n p q degree basis using (module Row; module In; module Ch; module Cup; comparison; Normalized)
  module In (k : ℕ) (le : k ≤ d) where
    module I = B.In k le using (when-missing; when-present; synthesis; terms)
    h = d ∸ k
    H = coHomGr h ℤ/2 Y
    Label = Σ (F.Fin n) (λ i → k ≡ p i)
    V = ΠAbGroup {X = Label} (λ _ → ℤ/2)
    module With (chart : AbGroupEquiv H V) (align : (i : Label) → q (i .fst) ≡ h) where
      γ : Label → AbGroupHom H ℤ/2
      γ j = compGroupHom (GroupEquiv→GroupHom chart) ((λ z → z j) , makeIsGroupHom λ _ _ → refl)
      basic : Label → H .fst
      basic i = subst (λ t → coHom t ℤ/2 Y) (align i) ST.∣ basis (i .fst) ∣₂
      module Reads (hit : (j : Label) → γ j .fst (basic j) ≡ fone)
        (miss : (j i : Label) → ¬ (i .fst ≡ j .fst) → γ j .fst (basic i) ≡ fzero) where
        private
          bit : ∀ j i s → γ j .fst (ℤ/2-elim (0ₕ h) (basic i) s) ≡ ℤ/2-elim fzero (γ j .fst (basic i)) s
          bit j i = ℤ/2-elim (IsGroupHom.pres1 (γ j .snd)) refl
          one : (z : V .fst) (j : Label) → γ j .fst (I.terms z (j .fst)) ≡ z j
          one z j = cong (γ j .fst) (I.when-present z (j .fst) (j .snd) (align j)) ∙ bit j j (z j)
            ∙ ℤ/2-elim {A = λ s → ℤ/2-elim fzero (γ j .fst (basic j)) s ≡ s} refl (hit j) (z j)
          none : (z : V .fst) (j : Label) (i : F.Fin n) → ¬ (i ≡ j .fst) → γ j .fst (I.terms z i) ≡ fzero
          none z j i ne = cases (discreteℕ k (p i))
            where
            cases : Dec (k ≡ p i) → γ j .fst (I.terms z i) ≡ fzero
            cases (no a) = cong (γ j .fst) (I.when-missing z i a) ∙ IsGroupHom.pres1 (γ j .snd)
            cases (yes a) = cong (γ j .fst) (I.when-present z i a (align (i , a))) ∙ bit j (i , a) (z (i , a))
              ∙ ℤ/2-elim {A = λ s → ℤ/2-elim fzero (γ j .fst (basic (i , a))) s ≡ fzero} refl (miss j (i , a) ne) (z (i , a))
          fold : (j : Label) (m : ℕ) (f : F.Fin m → H .fst) → γ j .fst (B.Ch.S.total-class h m f) ≡ Sum.total ℤ/2 m (λ i → γ j .fst (f i))
          fold j zero f = IsGroupHom.pres1 (γ j .snd)
          fold j (suc m) f = IsGroupHom.pres· (γ j .snd) _ _ ∙ cong (AbGroupStr._+_ (ℤ/2 .snd) (γ j .fst (f F.zero))) (fold j m _)
        evaluates : (z : V .fst) → chart .fst .fst (I.synthesis z) ≡ z
        evaluates z = funExt λ j → fold j n (I.terms z) ∙ Sum.only ℤ/2 (j .fst) _ (none z j) ∙ one z j
        verifies : isEquiv I.synthesis
        verifies = subst isEquiv (funExt λ z → sym (cong (invEq (chart .fst)) (evaluates z)) ∙ retEq (chart .fst) (I.synthesis z)) (invEquiv (chart .fst) .snd)
