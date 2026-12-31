{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module KilledTrack where

-- A map identifying two distinct tracks in a path space
-- kills every based 2-loop when there are only two components.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (Pointed₀; typ; pt; _→∙_; const∙)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Data.Empty as Empty using (⊥)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Loopspace using (Ω; ΩfunExtIso)
open import TwoComponents using (Two)

private
  module _ {X Y : Type₀} (f : X → Y) (x : X)
    (small : Two (Path (x ≡ x) refl refl)) where
    Goal = (u : Path (x ≡ x) refl refl) → PT.∥ cong (cong f) u ≡ refl ∥₁

    abstract
      collapse : (y : X) (p q : x ≡ y) (r s : p ≡ q) →
        (r ≡ s → ⊥) → cong (cong f) r ≡ cong (cong f) s → Goal
      collapse y p = J (λ y p → (q : x ≡ y) (r s : p ≡ q) →
        (r ≡ s → ⊥) → cong (cong f) r ≡ cong (cong f) s → Goal)
        (λ q r → J (λ q r → (s : refl ≡ q) →
          (r ≡ s → ⊥) → cong (cong f) r ≡ cong (cong f) s → Goal)
          (λ s n c u → PT.map (λ
            { (inl d) → Empty.rec (n d)
            ; (inr (inl d)) → cong (cong (cong f)) (sym d)
            ; (inr (inr d)) → cong (cong (cong f)) (sym d) ∙ sym c })
            (small refl s u)) r) p

module At (X : Pointed₀) {B : Type₀} (f : typ X → B) (Y : Pointed₀) where
  Z : Pointed₀
  Z = B , f (pt X)
  pre : {W : Pointed₀} → Z →∙ W → X →∙ W
  pre (g , p) = (λ x → g (f x)) , p

  private
    module A = Iso (ΩfunExtIso Z Y)
    module C = Iso (ΩfunExtIso Z (Ω Y))

  abstract
    kill : Two (Z →∙ Ω (Ω Y)) →
      {a b : Z →∙ Ω Y} (p q : a ≡ b) → (p ≡ q → ⊥) → cong pre p ≡ cong pre q →
      (u : Z →∙ Ω (Ω Y)) → PT.∥ pre u ≡ const∙ _ _ ∥₁
    kill small {a} {b} p q n c u =
      PT.map (cong (λ r → Iso.fun (ΩfunExtIso X (Ω Y)) (cong (Iso.fun (ΩfunExtIso X Y)) r)))
        (collapse (pre {Y}) (const∙ Z Y) base _ (A.inv a) (A.inv b)
          (cong A.inv p) (cong A.inv q) (λ r → n (cong (cong A.fun) r))
          (cong (cong (Iso.inv (ΩfunExtIso X Y))) c)
          (cong A.inv (C.inv u)))
      where
      base : Two (Path (const∙ Z Y ≡ const∙ Z Y) refl refl)
      base r s t = PT.map (λ
        { (inl d) → inl (cong (λ e → cong A.inv (C.inv e)) d)
        ; (inr (inl d)) → inr (inl (cong (λ e → cong A.inv (C.inv e)) d))
        ; (inr (inr d)) → inr (inr (cong (λ e → cong A.inv (C.inv e)) d)) })
        (small (C.fun (cong A.fun r)) (C.fun (cong A.fun s)) (C.fun (cong A.fun t)))
