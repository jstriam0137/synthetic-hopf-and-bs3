{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Algebra.DifferentialEquivalenceTransfer where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; invGroupEquiv)

module At {S T S′ T′ A B : AbGroup ℓ-zero} (d : AbGroupHom S T) (d′ : AbGroupHom S′ T′)
  (s : AbGroupEquiv S S′) (t : AbGroupEquiv T T′) (eq : (x : S .fst) → t .fst .fst (d .fst x) ≡ d′ .fst (s .fst .fst x))
  (u : AbGroupEquiv S A) (v : AbGroupEquiv T B) (a : A .fst) (b : B .fst) (z : S .fst) (reads-z : u .fst .fst z ≡ a) (hit : v .fst .fst (d .fst z) ≡ b) where
  source : AbGroupEquiv S′ A
  source = compGroupEquiv (invGroupEquiv s) u
  target : AbGroupEquiv T′ B
  target = compGroupEquiv (invGroupEquiv t) v
  generator : S′ .fst
  generator = s .fst .fst z
  reads : source .fst .fst generator ≡ a
  reads = cong (u .fst .fst) (retEq (s .fst) z) ∙ reads-z
  value : target .fst .fst (d′ .fst generator) ≡ b
  value = cong (target .fst .fst) (sym (eq z)) ∙ cong (v .fst .fst) (retEq (t .fst) (d .fst z)) ∙ hit
