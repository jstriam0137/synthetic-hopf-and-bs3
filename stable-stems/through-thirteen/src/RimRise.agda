{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimRise where

-- Postcompose a live square and transpose it across adjunction.
-- Nonvanishing of the postcomposed value is the only input.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (north; south; merid; Susp; Susp∙; suspFun; suspFun∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂; ∥_∥₂)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Homotopy.Connected
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Relation.Nullary using (¬_)

open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import SuspendedClasses using (pointed)
open import RimWalk
open import RimTranspose
open Walk

module _ {X C B : Type₀} {Z Y : Pointed₀} {f : C → typ Z} {d : C → C} {h : B → C}
  {r : X → C} {s : X → B} (g : Z →∙ Ω Y) (F : C → pt Y ≡ pt Y)
  (eq : fst g ∘ f ≡ F) (w : Walk {z = pt Z} f d h r s) where
  private
    D₀ : (z : typ (Ω Y)) (f : C → typ (Ω Y)) → Type₀
    D₀ z f = Σ[ v ∈ Walk {z = z} f d h r s ] Live v

  abstract
    lift-live : isConnected 4 (typ Y) →
      ¬ (∣ g ∘∙ value w ∣₂ ≡ ∣ const∙ _ _ ∣₂) → D₀ refl F
    lift-live conn detected = transport (λ i → D₀ (snd g i) (eq i))
      (post (fst g) w , λ zero → detected (T.rec (ST.squash₂ _ _) (λ e →
        pointed (isConnectedPath 3 conn _ _) _ _ (natural (fst g) w ∙ cong fst e ∙ funExt (λ _ → snd g)))
          (Iso.fun ST.PathIdTrunc₀Iso zero)))

    rise : X → isConnected 4 (typ Y) →
      ¬ (∣ g ∘∙ value w ∣₂ ≡ ∣ const∙ _ _ ∣₂) →
      Σ[ v ∈ Walk {z = pt Y} (adj F) (suspFun d) (suspFun h) (suspFun r) (suspFun s) ] Live v
    rise x₀ conn detected =
      let u = lift-live conn detected in
      Rise.up (fst u) , Rise.survives (fst u) x₀ conn (snd u)
