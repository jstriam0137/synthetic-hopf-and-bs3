{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
-- Adapted from StemThree.QuaternionicSuspension.
module StemSeven.HighSuspension where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Int.Base using (ℤ)
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.HITs.Susp using (north; south; merid; suspFun∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (idGroupHom; compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemThree.QuaternionicSuspension using (literal-is-pointed)

suspend-class : (k : ℕ) → GroupHom (π'Gr 15 (S₊∙ 9)) (π'Gr (15 + k) (S₊∙ (9 + k)))
suspend-class zero = idGroupHom
suspend-class (suc k) = compGroupHom (suspend-class k) (suspMapπ'Hom (15 + k))

module On (h : S₊∙ 15 →∙ S₊∙ 8) where
  suspended-class : π' 16 (S₊∙ 9)
  suspended-class = ST.∣ suspMap 14 h ∣₂

  literal : (k : ℕ) → S₊∙ (15 + k) →∙ S₊∙ (8 + k)
  literal zero = h
  literal (suc k) = suspFun∙ (fst (literal k))

  tracks-suspension : (k : ℕ) → fst (suspend-class k) suspended-class ≡ ST.∣ literal (suc k) ∣₂
  tracks-suspension zero = cong ST.∣_∣₂ (sym (literal-is-pointed 14 h))
  tracks-suspension (suc k) = cong (fst (suspMapπ'Hom (15 + k))) (tracks-suspension k)
    ∙ cong ST.∣_∣₂ (sym (literal-is-pointed (15 + k) (literal (suc k))))

  annihilation-transfers : (k : ℕ) (m : ℤ)
    → (m ℤ[ π'Gr 15 (S₊∙ 9) ]· suspended-class) ≡ 1π' 16
    → (m ℤ[ π'Gr (15 + k) (S₊∙ (9 + k)) ]· ST.∣ literal (suc k) ∣₂) ≡ 1π' (16 + k)
  annihilation-transfers k m killed = cong (m ℤ[ π'Gr (15 + k) (S₊∙ (9 + k)) ]·_) (sym (tracks-suspension k))
    ∙ sym (homPresℤ· (suspend-class k) suspended-class m)
    ∙ cong (fst (suspend-class k)) killed ∙ IsGroupHom.pres1 (snd (suspend-class k))
