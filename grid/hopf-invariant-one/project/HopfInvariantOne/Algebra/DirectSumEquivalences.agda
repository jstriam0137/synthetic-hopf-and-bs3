{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.DirectSumEquivalences where

-- Concrete direct-sum equivalences needed to present the finite tensor
-- resolution by free coefficient modules. All maps compute on the
-- actual direct-sum basis; both inverse identities use its eliminator.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import Cubical.Algebra.DirectSum.DirectSumHIT.UniversalProperty as UP
import HopfInvariantOne.Algebra.DirectSumSelection as Selection

module Components (I : Type₀) (A B : I → AbGroup ℓ-zero)
  (e : (i : I) → AbGroupEquiv (A i) (B i)) where
  private
    module S = Selection.Construction I A
    module T = Selection.Construction I B

  forward : AbGroupHom S.Total T.Total
  forward = UP.⊕HIT→H-hom I S.Carrier S.structure T.Total
    (λ i → compGroupHom (GroupEquiv→GroupHom (e i)) (T.basis i))

  backward : AbGroupHom T.Total S.Total
  backward = UP.⊕HIT→H-hom I T.Carrier T.structure S.Total
    (λ i → compGroupHom (GroupEquiv→GroupHom (invGroupEquiv (e i))) (S.basis i))

  forward-backward : (x : T.Total .fst) → forward .fst (backward .fst x) ≡ x
  forward-backward = T.hom-agreement T.Total (compGroupHom backward forward) idGroupHom
    (λ i b → cong (T.basis i .fst) (secEq (e i .fst) b))

  backward-forward : (x : S.Total .fst) → backward .fst (forward .fst x) ≡ x
  backward-forward = S.hom-agreement S.Total (compGroupHom forward backward) idGroupHom
    (λ i a → cong (S.basis i .fst) (retEq (e i .fst) a))

  equivalence : AbGroupEquiv S.Total T.Total
  equivalence .fst = isoToEquiv
    (iso (forward .fst) (backward .fst) forward-backward backward-forward)
  equivalence .snd = forward .snd

module Singleton (A : AbGroup ℓ-zero) where
  private module S = Selection.Construction Unit (λ _ → A)

  forward : AbGroupHom S.Total A
  forward = UP.⊕HIT→H-hom Unit S.Carrier S.structure A (λ _ → idGroupHom)

  backward : AbGroupHom A S.Total
  backward = S.basis tt

  forward-backward : (x : A .fst) → forward .fst (backward .fst x) ≡ x
  forward-backward x = refl

  backward-forward : (x : S.Total .fst) → backward .fst (forward .fst x) ≡ x
  backward-forward = S.hom-agreement S.Total (compGroupHom forward backward) idGroupHom
    (λ { tt a → refl })

  equivalence : AbGroupEquiv S.Total A
  equivalence .fst = isoToEquiv
    (iso (forward .fst) (backward .fst) forward-backward backward-forward)
  equivalence .snd = forward .snd

module Reindex (I J : Type₀) (e : I ≃ J) (A : AbGroup ℓ-zero) where
  private
    module S = Selection.Construction I (λ _ → A)
    module T = Selection.Construction J (λ _ → A)

  forward : AbGroupHom S.Total T.Total
  forward = UP.⊕HIT→H-hom I S.Carrier S.structure T.Total
    (λ i → T.basis (e .fst i))

  backward : AbGroupHom T.Total S.Total
  backward = UP.⊕HIT→H-hom J T.Carrier T.structure S.Total
    (λ j → S.basis (invEq e j))

  forward-backward : (x : T.Total .fst) → forward .fst (backward .fst x) ≡ x
  forward-backward = T.hom-agreement T.Total (compGroupHom backward forward) idGroupHom
    (λ j a → cong (λ k → T.basis k .fst a) (secEq e j))

  backward-forward : (x : S.Total .fst) → backward .fst (forward .fst x) ≡ x
  backward-forward = S.hom-agreement S.Total (compGroupHom forward backward) idGroupHom
    (λ i a → cong (λ k → S.basis k .fst a) (retEq e i))

  equivalence : AbGroupEquiv S.Total T.Total
  equivalence .fst = isoToEquiv
    (iso (forward .fst) (backward .fst) forward-backward backward-forward)
  equivalence .snd = forward .snd
