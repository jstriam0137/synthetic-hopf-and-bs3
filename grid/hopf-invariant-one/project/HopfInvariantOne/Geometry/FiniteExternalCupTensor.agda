{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteExternalCupTensor where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; isSetℕ; module PlusBis)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Empty using (⊥)
import Cubical.Data.FinData.Base as F
open import Cubical.Algebra.Ring.Base
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; makeIsGroupHom; invGroupEquiv; GroupEquiv→GroupHom)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomGr; coHomFun; 0ₕ)
import Cubical.Cohomology.EilenbergMacLane.CupProduct as Cup
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.FiniteExternalCupKunnethAxis as Axis
import HopfInvariantOne.Geometry.FiniteExternalCupKunnethGroup as K
open PlusBis

module At (Y : Type₀) (R : Ring ℓ-zero) (d n : ℕ) (p q : F.Fin n → ℕ)
  (degree : (i : F.Fin n) → (p i +' q i) ≡ d)
  (basis : (i : F.Fin n) → Y → EM (Ring→AbGroup R) (q i)) (A : Type₀) where
  G = Ring→AbGroup R
  H : ℕ → Type₀
  H t = coHom t G (A × Y)
  module M = Axis.At Y R d n p q degree basis A using (module Cup; basic; reads; on; off)
  module Ge = K.At Y R d n p q degree basis A using (comparison)
  tensor : (k m : ℕ) → coHom k G A → coHom m G Y → H (k +' m)
  tensor k m x y = Cup._⌣_ {G'' = R} {n = k} {m = m} (coHomFun k fst x) (coHomFun m snd y)
  private
    change : (v w : ℕ) (e : v ≡ w) (f : A × Y → EM G v) → subst H e ST.∣ f ∣₂ ≡ ST.∣ (λ z → subst (EM G) e (f z)) ∣₂
    change v w e = J (λ w e → (f : A × Y → EM G v) → subst H e ST.∣ f ∣₂ ≡ ST.∣ (λ z → subst (EM G) e (f z)) ∣₂)
      (λ f → transportRefl ST.∣ f ∣₂ ∙ cong ST.∣_∣₂ (funExt λ z → sym (transportRefl (f z)))) e
  agrees : (i : F.Fin n) (e : p i +' q i ≡ d) (x : coHom (p i) G A) → subst H e (tensor (p i) (q i) x ST.∣ basis i ∣₂) ≡ M.basic i x
  agrees i e = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong (λ a → subst H a (tensor (p i) (q i) ST.∣ f ∣₂ ST.∣ basis i ∣₂)) (isSetℕ _ _ e (degree i))
    ∙ change (p i +' q i) d (degree i) _
  module Coordinates (equiv : isEquiv (M.Cup.Φ .fst)) where
    projection : (j : F.Fin n) → AbGroupHom (coHomGr d G (A × Y)) (coHomGr (p j) G A)
    projection j = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv (Ge.comparison equiv))) ((λ xs → xs j) , makeIsGroupHom λ _ _ → refl)
    selected : (i : F.Fin n) (e : p i +' q i ≡ d) (x : coHom (p i) G A) → projection i .fst (subst H e (tensor (p i) (q i) x ST.∣ basis i ∣₂)) ≡ x
    selected i e x = cong (projection i .fst) (agrees i e x) ∙ funExt⁻ (M.reads equiv i x) i ∙ M.on i x
    missing : (i j : F.Fin n) → (i ≡ j → ⊥) → (e : p i +' q i ≡ d) (x : coHom (p i) G A) →
      projection j .fst (subst H e (tensor (p i) (q i) x ST.∣ basis i ∣₂)) ≡ 0ₕ (p j)
    missing i j ne e x = cong (projection j .fst) (agrees i e x) ∙ funExt⁻ (M.reads equiv i x) j ∙ M.off i j ne x
