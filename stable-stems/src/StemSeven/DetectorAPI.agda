{-# OPTIONS --safe --cubical --guardedness #-}
module StemSeven.DetectorAPI where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Fin.Base using (fone; fzero)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms using (GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)

private
  G = π'Gr 15 (S₊∙ 9)
  E = suspMapπ'Hom {A = S₊∙ 8} 14
  E₀ = suspMapπ'Hom {A = S₊∙ 7} 13

record Detector (h : S₊∙ 15 →∙ S₊∙ 8) : Type₀ where
  field
    read : GroupHom G (ℤGroup/ 2)
    at-hopf : fst read ∣ suspMap 14 h ∣₂ ≡ fone
    twice-suspended : (t : fst (π'Gr 13 (S₊∙ 7)))
      → fst read (fst E (fst E₀ t)) ≡ fzero
    kills-involution : (z : fst G)
      → pos 2 ℤ[ G ]· z ≡ 1π' 16 → fst read z ≡ fzero
