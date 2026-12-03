{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.StableMilnorBarTestRestriction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; zero; suc; predℕ; suc-predℕ; discreteℕ; injSuc)
open import Cubical.Data.Nat.Order using (_<_; ¬-<-zero)
open import Cubical.Data.Bool using (true; false; Bool; false≢true)
open import Cubical.Data.Sigma using (Σ-syntax)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Relation.Nullary using (¬_; yes; no)
import Cubical.Data.Empty as Empty
import Cubical.Data.FinData.Base as F
import Cubical.Data.List as L
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Algebra.MilnorFullCofaces as Full
import HopfInvariantOne.Algebra.MilnorBigraded as BG
import HopfInvariantOne.Algebra.MilnorNormalized as MN
import HopfInvariantOne.Algebra.MilnorMultidegreeBasis as Mixed
import HopfInvariantOne.Algebra.MilnorPositiveGradedRows as Graded
import HopfInvariantOne.Geometry.StableMilnorBarCoordinates as Actual
import HopfInvariantOne.Geometry.StableNormalizedMilnorBarTerms as Term
import HopfInvariantOne.Geometry.StableNormalizedBarWordPairing as Word
import HopfInvariantOne.Geometry.MilnorWordProfileSeparation as Split

private
  compare : (n : ℕ) (f g : F.Fin n → ℕ) →
    ((i : F.Fin n) → f i ≡ g i) ⊎ (Σ[ i ∈ F.Fin n ] (¬ (f i ≡ g i)))
  compare zero f g = inl λ ()
  compare (suc n) f g with discreteℕ (f F.zero) (g F.zero)
  ... | no ne = inr (F.zero , ne)
  ... | yes p with compare n (λ i → f (F.suc i)) (λ i → g (F.suc i))
  ... | inl same = inl λ { F.zero → p ; (F.suc i) → same i }
  ... | inr (i , ne) = inr (F.suc i , ne)

module At (ss : L.List Actual.Slot) (ws : Word.Words ss) (d : ℕ) where
  n = L.length ss
  f = Split.profile ss
  module T = Term.At ss using (module P; comparison)
  module G = Graded.At n d using (module P; module Free; Rows; slot-degree; basis; representative)
  module V = Word.At.Evaluation ss ws using (left; right; agrees)
  χ = Word.Read.χ ss ws
  private
    forget = compGroupHom (BG.include d n) (MN.include n)
    project = T.P.B.Selected.project
    projectRead : AbGroupHom (Full.A n) Scalars
    projectRead = compGroupHom project V.right
    normalizedRead = compGroupHom forget χ
    measured = compGroupHom forget projectRead
    axes : ∀ r b → measured .fst (G.basis .fst .fst (G.Free.basis r .fst b)) ≡ normalizedRead .fst (G.basis .fst .fst (G.Free.basis r .fst b))
    axes r false = IsGroupHom.pres1 (compGroupHom (G.Free.basis r) (compGroupHom (GroupEquiv→GroupHom G.basis) measured) .snd)
      ∙ sym (IsGroupHom.pres1 (compGroupHom (G.Free.basis r) (compGroupHom (GroupEquiv→GroupHom G.basis) normalizedRead) .snd))
    axes r true = cong (projectRead .fst) (G.representative r) ∙ test ∙ sym (cong (χ .fst) (G.representative r))
      where
      rows = r .fst
      m = G.P.encode rows
      q : F.Fin n → ℕ
      q s = predℕ (G.slot-degree rows s)
      eq : ∀ s → G.slot-degree rows s ≡ suc (q s)
      eq s = suc-predℕ _ λ p → ¬-<-zero (subst (0 <_) p (r .snd .fst s))
      source : Mixed.At.Rows n q
      source s = rows s .fst , rows s .snd , eq s
      chosen : (j : F.Fin n) → T.P.keep m ≡ true → f j ≡ q j
      chosen j e = injSuc (sym (Iso.inv T.P.index (m , e) j .snd .snd)
        ∙ cong (λ x → G.slot-degree x j) (Iso.ret G.P.presentation rows) ∙ eq j)
      misses : (i : F.Fin n) → ¬ (f i ≡ q i) → T.P.keep m ≡ false
      misses i ne = decide (T.P.keep m) refl
        where
        decide : (b : Bool) → T.P.keep m ≡ b → T.P.keep m ≡ false
        decide true e = Empty.rec (ne (chosen i e))
        decide false e = e
      cases : ((j : F.Fin n) → f j ≡ q j) ⊎ (Σ[ j ∈ F.Fin n ] (¬ (f j ≡ q j))) →
        projectRead .fst (T.P.B.P.monomial-value m) ≡ χ .fst (T.P.B.P.monomial-value m)
      cases (inl same) = cong (χ .fst) (T.P.B.S.select-included T.P.keep m (T.P.selected target))
        where
        target : T.P.Rows
        target s = rows s .fst , rows s .snd , eq s ∙ cong suc (sym (same s))
      cases (inr (i , ne)) = cong (χ .fst) (T.P.B.S.select-excluded T.P.keep m (misses i ne)) ∙ IsGroupHom.pres1 (χ .snd)
        ∙ sym (Split.vanishes ss ws q source i ne)
      test = cases (compare n f q)
    fixed : ∀ z → measured .fst z ≡ normalizedRead .fst z
    fixed z = cong (measured .fst) (sym (secEq (G.basis .fst) z))
      ∙ G.Free.hom-agreement Scalars (compGroupHom (GroupEquiv→GroupHom G.basis) measured) (compGroupHom (GroupEquiv→GroupHom G.basis) normalizedRead) axes (invEq (G.basis .fst) z)
      ∙ cong (normalizedRead .fst) (secEq (G.basis .fst) z)

  -- Applies to every cochain of this total degree. A homogeneous word tensor
  -- reads exactly the corresponding multidegree component of that cochain.
  agrees : (z : BG.N d n .fst) →
    T.comparison .fst .fst (T.P.B.Selected.project .fst (z .fst .fst)) .fst (Actual.pure ss (Word.input ss ws)) ≡ χ .fst (z .fst .fst)
  agrees z = V.agrees (project .fst (z .fst .fst)) ∙ fixed z
