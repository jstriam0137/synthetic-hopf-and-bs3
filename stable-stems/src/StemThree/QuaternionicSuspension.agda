{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module StemThree.QuaternionicSuspension where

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
-- The literal suspension keeps the southern pole. The comparison records
-- its contraction to the pointed suspension used by the homotopy group.
literal-is-pointed : {A : Pointed₀} (n : ℕ) (f : S₊∙ (suc n) →∙ A)
  → suspFun∙ (fst f) ≡ suspMap n f
literal-is-pointed n f k .fst north = north
literal-is-pointed {A} n f k .fst south = merid (pt A) (~ k)
literal-is-pointed {A} n f k .fst (merid a i) =
  compPath-filler (merid (fst f a)) (sym (merid (pt A))) k i
literal-is-pointed n f k .snd = refl

suspend-class : (k : ℕ) → GroupHom (π'Gr 7 (S₊∙ 5)) (π'Gr (7 + k) (S₊∙ (5 + k)))
suspend-class zero = idGroupHom
suspend-class (suc k) = compGroupHom (suspend-class k) (suspMapπ'Hom (7 + k))

module On (h : S₊∙ 7 →∙ S₊∙ 4) where
  suspended-class : π' 8 (S₊∙ 5)
  suspended-class = ST.∣ suspMap 6 h ∣₂

  literal : (k : ℕ) → S₊∙ (7 + k) →∙ S₊∙ (4 + k)
  literal zero = h
  literal (suc k) = suspFun∙ (fst (literal k))

  tracks-suspension : (k : ℕ) → fst (suspend-class k) suspended-class ≡ ST.∣ literal (suc k) ∣₂
  tracks-suspension zero = cong ST.∣_∣₂ (sym (literal-is-pointed 6 h))
  tracks-suspension (suc k) = cong (fst (suspMapπ'Hom (7 + k))) (tracks-suspension k)
    ∙ cong ST.∣_∣₂ (sym (literal-is-pointed (7 + k) (literal (suc k))))

  annihilation-transfers : (k : ℕ) (m : ℤ)
    → (m ℤ[ π'Gr 7 (S₊∙ 5) ]· suspended-class) ≡ 1π' 8
    → (m ℤ[ π'Gr (7 + k) (S₊∙ (5 + k)) ]· ST.∣ literal (suc k) ∣₂) ≡ 1π' (8 + k)
  annihilation-transfers k m killed = cong (m ℤ[ π'Gr (7 + k) (S₊∙ (5 + k)) ]·_) (sym (tracks-suspension k))
    ∙ sym (homPresℤ· (suspend-class k) suspended-class m)
    ∙ cong (fst (suspend-class k)) killed ∙ IsGroupHom.pres1 (snd (suspend-class k))
