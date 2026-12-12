{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.PointedPowerTest where

-- Use the constructed odd operation directly, without the change of
-- basepoint involved in taking loops of the degree-five operation.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (∙∙lCancel)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure using (0ₖ)
open import Cubical.ZCohomology.Properties using (Kn→ΩKn+1)
open import StemSeven.JamesModThreeWeak using (module Twelve; cube)
open import StemSeven.JamesAdemCube using (zero-cube)
open import StemSeven.ReducedPowerTest using (ThreeLaw; module With; eight; Null)

private
  abstract
    change : {X : Type₀} {B T : Pointed₀} (a : X → typ (Ω T))
      (k : X → typ (Ω B)) (f : B →∙ T)
      (eq : (x : X) → fst (Ω→ f) (k x) ≡ a x) →
      (x : X) → cong (fst f) (k x) ≡ refl → a x ≡ refl
    change a k f eq x p = sym (eq x)
      ∙ cong (λ q → sym (snd f) ∙∙ q ∙∙ snd f) p ∙ ∙∙lCancel (snd f)

    via : {X U V : Type₀} (x₀ : X) (a : X → U) (b : X → V) (u : U) (v : V)
      (p : a x₀ ≡ u) (q : b x₀ ≡ v) (g : U → V) (e : (x : X) → b x ≡ g (a x)) →
      (x : X) → a x ≡ u → b x ≡ v
    via x₀ a b u v p q g e x r = e x ∙ cong g (r ∙ sym p) ∙ sym (e x₀) ∙ q

module On (h : ThreeLaw) where
  open With h
  φ = fst odd
  red : coHomK 4 → Twelve.Z
  red x = Twelve.ρ (cube x)
  FibreLaw = (x : coHomK 4) → φ x ≡ refl → red x ≡ Twelve.ρ (0ₖ 12)

  abstract
    to-null : FibreLaw → Null h
    to-null law x p = law x (change φ (Kn→ΩKn+1 4) p₅ at-four x p)

    factor : (g : typ eight → Twelve.Z) → ((x : coHomK 4) → red x ≡ g (φ x)) → FibreLaw
    factor = via (0ₖ 4) φ red refl (Twelve.ρ (0ₖ 12)) (snd odd) (cong Twelve.ρ zero-cube)
