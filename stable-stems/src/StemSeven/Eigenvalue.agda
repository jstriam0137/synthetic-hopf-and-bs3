{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module StemSeven.Eigenvalue where

-- Finite algebra for an Adams operation. No axioms about K-theory are
-- imported. The geometric inputs will be explicit parameters in ConeTest.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int using (ℤ; pos; -_; _+_; _·_; ·DistL+; ·Assoc; ·Comm; ·IdR)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Nat.Mod using (_mod_)
open import Cubical.Data.Fin.Base using (fone; fzero)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; IsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·≡·; rUnitℤ·; rUnitℤ·ℤ)
open import StemThree.CyclicCoordinateBound using (modulo)

private
  T = ℤGroup/ 240
  q = modulo 239
  ρ = fst q
  module Z = GroupStr (snd ℤGroup)
  module M = GroupStr (snd T)
  open IsGroupHom

Unit240 : ℤ → Type₀
Unit240 c = Σ[ v ∈ ℤ ] ρ (v · c) ≡ fone

positive : Unit240 (pos 1)
positive = pos 1 , refl

negative : Unit240 (- pos 1)
negative = - pos 1 , refl

private
  abstract
    scale : (k b : ℤ) → ρ (k · b) ≡ k ℤ[ T ]· ρ b
    scale k b = cong ρ (ℤ·≡· k b) ∙ homPresℤ· q b k

    gap : (d : ℤ) → ρ (pos 256 · d) ≡ ρ (pos 16 · d)
    gap d = cong ρ (·DistL+ (pos 240) (pos 16) d)
      ∙ pres· (snd q) (pos 240 · d) (pos 16 · d)
      ∙ cong (M._· ρ (pos 16 · d)) (cong ρ (·Comm (pos 240) d) ∙ scale d (pos 240) ∙ rUnitℤ· T d)
      ∙ M.·IdL _

    scaled-zero : (m c d : ℤ) → (m · c) + (pos 256 · d) ≡ pos 16 · d → ρ (m · c) ≡ fzero
    scaled-zero m c d p = GroupTheory.1gUniqueL T (ρ (pos 256 · d))
      (sym (pres· (snd q) (m · c) (pos 256 · d)) ∙ cong ρ p ∙ sym (gap d))

abstract
  denominator : (c : ℤ) → Unit240 c → (m : ℕ) (d : ℤ)
    → (pos m · c) + (pos 256 · d) ≡ pos 16 · d → m mod 240 ≡ 0
  denominator c (v , unit) m d p = cong fst (
    cong ρ (sym (·IdR (pos m))) ∙ scale (pos m) (pos 1)
    ∙ cong (pos m ℤ[ T ]·_) (sym unit)
    ∙ sym (scale (pos m) (v · c))
    ∙ cong ρ (·Assoc (pos m) v c ∙ cong (_· c) (·Comm (pos m) v) ∙ sym (·Assoc v (pos m) c))
    ∙ scale v (pos m · c) ∙ cong (v ℤ[ T ]·_) (scaled-zero (pos m) c d p) ∙ rUnitℤ· T v)

-- In coordinates a,b the bottom coordinate of y is m and the top
-- coordinate is d. Applying the second coordinate to ψ(y) = 16y gives
-- m c + 256d = 16d, hence m = 0 mod 240 if c is a unit.
module Matrix (B : Group₀) (top : GroupHom B ℤGroup)
  (ψ : GroupHom B B) (a b : fst B) (c : ℤ)
  (ta : fst top a ≡ pos 0) (tb : fst top b ≡ pos 1)
  (pa : fst ψ a ≡ GroupStr._·_ (snd B) (pos 16 ℤ[ B ]· a) (c ℤ[ B ]· b))
  (pb : fst ψ b ≡ pos 256 ℤ[ B ]· b) where
  private
    module V = GroupStr (snd B)
    read = fst top
    op = fst ψ
    line : (u : fst B) (k : ℤ) → read (k ℤ[ B ]· u) ≡ k · read u
    line u k = homPresℤ· top u k ∙ sym (ℤ·≡· k (read u))
    read-zero : (k : ℤ) → read (k ℤ[ B ]· a) ≡ pos 0
    read-zero k = homPresℤ· top a k ∙ cong (k ℤ[ ℤGroup ]·_) ta ∙ rUnitℤ· ℤGroup k
    read-one : (k : ℤ) → read (k ℤ[ B ]· b) ≡ k
    read-one k = homPresℤ· top b k ∙ cong (k ℤ[ ℤGroup ]·_) tb ∙ rUnitℤ·ℤ k

    abstract
      row-a : read (op a) ≡ c
      row-a = cong read pa ∙ pres· (snd top) _ _
        ∙ cong₂ _+_ (read-zero (pos 16)) (read-one c) ∙ Z.·IdL _
      row-b : read (op b) ≡ pos 256
      row-b = cong read pb ∙ read-one (pos 256)

  elem : ℤ → ℤ → fst B
  elem m d = (m ℤ[ B ]· a) V.· (d ℤ[ B ]· b)

  abstract
    equation : (m d : ℤ) → op (elem m d) ≡ pos 16 ℤ[ B ]· elem m d
      → (m · c) + (pos 256 · d) ≡ pos 16 · d
    equation m d eigen = sym left ∙ cong read eigen ∙ line (elem m d) (pos 16)
      ∙ cong (pos 16 ·_) (pres· (snd top) _ _ ∙ cong₂ _+_ (read-zero m) (read-one d) ∙ Z.·IdL _)
      where
      left : read (op (elem m d)) ≡ (m · c) + (pos 256 · d)
      left = cong read (pres· (snd ψ) _ _ ∙ cong₂ V._·_ (homPresℤ· ψ a m) (homPresℤ· ψ b d))
        ∙ pres· (snd top) _ _
        ∙ cong₂ _+_ (line (op a) m ∙ cong (m ·_) row-a)
          (line (op b) d ∙ cong (d ·_) row-b ∙ ·Comm d (pos 256))
