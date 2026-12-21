{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module IntegralWindow where

-- Normalize an integer coordinate on which translations by i add i·m.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Mod using (<→mod≡id)
open import Cubical.Data.Nat.Order.Inductive using (<ᵗ→<)
open import Cubical.Data.Int using (ℤ; pos; _·_; _+_; -_; ·suc→0; isSetℤ)
open import Cubical.Data.Fin.Base using (Fin; toℕ-injective)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (ℤ·≡·; homPresℤ·; rUnitℤ·)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import StemThree.CyclicCoordinateBound using (modulo; modulo-zero-multiple)
open IsGroupHom

module Mod (n : ℕ) where
  private
    m = suc n
    f = modulo n
    module C = GroupStr (snd (ℤGroup/ m))
    module Z = GroupStr (snd ℤGroup)
    rep : Fin m → ℤ
    rep i = pos (fst i)

    opaque
      section : (i : Fin m) → fst f (rep i) ≡ i
      section i = toℕ-injective {k = m} (<→mod≡id _ m (<ᵗ→< {n = fst i} {m = m} (snd i)))

      step : (a x : ℤ) → fst f (a · pos m + x) ≡ fst f x
      step a x = pres· (snd f) (a · pos m) x ∙ cong (C._· fst f x)
        (cong (fst f) (ℤ·≡· a (pos m)) ∙ homPresℤ· f (pos m) a
          ∙ cong (λ z → Cubical.Algebra.Group.ZAction._ℤ[_]·_ a (ℤGroup/ m) z)
            (toℕ-injective {k = m} (Cubical.Data.Nat.Mod.zero-charac m))
          ∙ rUnitℤ· (ℤGroup/ m) a) ∙ C.·IdL _

  Normal : ℤ → Type₀
  Normal x = x ≡ rep (fst f x)

  opaque
    adjust : (x : ℤ) → Σ[ a ∈ ℤ ] Normal (a · pos m + x)
    adjust x = fst t , cong (Z._· x) (snd t) ∙ sym (Z.·Assoc y (Z.inv x) x)
      ∙ cong (y Z.·_) (Z.·InvL x) ∙ Z.·IdR y ∙ cong rep (sym (step (fst t) x))
      where
      y : ℤ
      y = rep (fst f x)
      t : Σ[ a ∈ ℤ ] a · pos m ≡ y + (- x)
      t = modulo-zero-multiple n (y + (- x)) (pres· (snd f) y (- x)
        ∙ cong₂ C._·_ (section (fst f x)) (presinv (snd f) x) ∙ C.·InvR _)

    unique : (a x : ℤ) → Normal x → Normal (a · pos m + x) → a ≡ pos 0
    unique a x p q = ·suc→0 a n (GroupTheory.1gUniqueL ℤGroup x
      (q ∙ cong rep (step a x) ∙ sym p))
