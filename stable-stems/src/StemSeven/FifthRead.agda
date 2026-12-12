{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.FifthRead where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws using (congFunct)
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Foundations.Transport using (substComposite; transport⁻Transport)
open import Cubical.Foundations.Univalence using (uaβ)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
open import Cubical.HITs.Susp using (merid; toSuspPointed)
import Cubical.HITs.James.Base as J
import Cubical.HITs.James.LoopSuspEquiv as JL
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as T
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.Properties
open import Cubical.ZCohomology.RingStructure.CupProduct
open import JamesThreeLetterProduct using (linear; quadratic; cubic)
open import StemSeven.JamesPowers
open import StemSeven.ProjectiveExtension using (L; power; basis; line; module CP)

bottom : L → coHomK 2
bottom p = ΩKn+1→Kn 2 (cong T.∣_∣ₕ p)

bottom-unit : (x : S) → bottom (toSuspPointed (S₊∙ 2) .fst x) ≡ u x
bottom-unit x = Iso.ret (Iso-Kn-ΩKn+1 2) (u x)

add : (p q : L) → bottom (p ∙ q) ≡ bottom p +ₖ bottom q
add p q = cong (ΩKn+1→Kn 2) (congFunct T.∣_∣ₕ p q)
  ∙ ΩKn+1→Kn-hom 2 (cong T.∣_∣ₕ p) (cong T.∣_∣ₕ q)

read : {X : Type₀} → (X → L) → coHom 2 X
read f = ST.∣ (λ x → bottom (f x)) ∣₂

power-read : {X : Type₀} (n : ℕ) (f : X → L) →
  read (λ x → power n (f x)) ≡ mul n (read f)
power-read zero f = cong ST.∣_∣₂ (funExt λ _ → ΩKn+1→Kn-refl 2)
power-read (suc k) f = cong ST.∣_∣₂ (funExt λ x → add (f x) (power k (f x)))
  ∙ cong (read f +ₕ_) (power-read k f)

private
  sphere = S₊∙ 2
  conn = isConnectedSubtr 2 1 (sphereConnected 2)
  code = JL.Code sphere conn
  σ = toSuspPointed sphere .fst
  words = fst (JL.ΩΣ≃J sphere conn)
  meridian : (x : S) (w : W) → subst code (merid x) w ≡ x J.∷ w
  meridian x w = uaβ (_ , JL.isEquiv∷ sphere conn x) w
  singleton : (x : S) → words (σ x) ≡ x J.∷ J.[]
  singleton x = substComposite code (merid x) (sym (merid (ptSn 2))) J.[]
    ∙ cong (subst code (sym (merid (ptSn 2)))) (meridian x J.[]
      ∙ J.unit (x J.∷ J.[]) ∙ sym (meridian (ptSn 2) _))
    ∙ transport⁻Transport (cong code (merid (ptSn 2))) _

  abstract
    compare : bottom ≡ (λ p → linear (words p))
    compare = isoFunInjective (elim.isIsoPrecompose σ 4
      (λ _ → coHomK 2 , T.isOfHLevelTrunc 4) (isConnectedσ 1 (sphereConnected 2))) _ _
      (funExt λ x → bottom-unit x ∙ sym (cong linear (singleton x) ∙ rUnitₖ 2 (u x)))


word-map : L → W
word-map = words

linear-read : {X : Type₀} (f : X → L) → read f ≡ ST.∣ (λ x → linear (word-map (f x))) ∣₂
linear-read f = cong (λ h → ST.∣ (λ x → h (f x)) ∣₂) compare
