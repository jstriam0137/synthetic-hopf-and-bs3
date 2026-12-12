{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module PowerFreeSquare where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡; isHomogeneousPath)
open import Cubical.Foundations.Equiv using (retEq)
open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit; rCancel; lCancel; assoc)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn)
open import Cubical.HITs.Sn.Multiplication using (⋀S; isEquiv-⋀S)
open import Cubical.HITs.SmashProduct using (_⋀∙_; SmashAdjIso)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath)
open import Cubical.Homotopy.Group.Base using (π'; 1π'; ·π'; ∙Π; ∙Π-comm)
open import Cubical.Homotopy.Group.SuspensionMap using (botᵣIso; hom-botᵣ⁻)
import SyntheticGeometry.Cellular.HomotopyDimension as Dim
open import PowerAgreement using (Null)
open import Cubical.Foundations.Function using (_∘_)

Y = S₊ 11
L = typ (Ω (S₊∙ 12))
W = Y → L
double : W → W
double h x = h x ∙ h x

Power : ℕ → Type₀
Power n = (v : π' (suc (suc n)) (S₊∙ 12)) → ·π' (suc n) v v ≡ 1π' (suc (suc n))

private
  module Adjoint (n : ℕ) where
    D = S₊∙ (suc n)
    E = D →∙ Ω (S₊∙ 12)
    iso = botᵣIso {A = S₊∙ 11} (suc n)
    adj = Iso.fun iso
    back = Iso.inv iso

    abstract
      formula : (f g : E) (x : typ D) →
        fst (back (∙Π (adj f) (adj g))) x ≡ fst f x ∙ fst g x
      formula f g x = cong (λ m → fst m x) (hom-botᵣ⁻ {A = S₊∙ 11} (suc n) (adj f) (adj g))
        ∙ cong₂ _∙_ (cong (λ m → fst m x) (Iso.ret iso f)) (cong (λ m → fst m x) (Iso.ret iso g))

      -- Pointed sphere maps commute up to a homotopy depending on the
      -- maps. No global commutativity of the loop multiplication is used.
      commute : (f g : E) (x : typ D) → fst f x ∙ fst g x ≡ fst g x ∙ fst f x
      commute f g x = sym (formula f g x)
        ∙ cong (λ m → fst (back m) x) (∙Π-comm (adj f) (adj g)) ∙ formula g f x

      twice : Power n → (g : E) → PT.∥ ((x : typ D) → fst g x ∙ fst g x ≡ refl) ∥₁
      twice power g = PT.map (λ p x → sym (formula g g x)
        ∙ cong (λ m → fst (back m) x) p ∙ sym (rUnit refl))
        (Iso.fun (ST.PathIdTrunc₀Iso {a = ∙Π (adj g) (adj g)} {b = const∙ _ _})
          (power ST.∣ adj g ∣₂))

  abstract
    cancel : (a b : L) → (a ∙ sym b) ∙ (a ∙ sym b) ≡ refl →
      b ∙ (a ∙ sym b) ≡ (a ∙ sym b) ∙ b → a ∙ a ≡ b ∙ b
    cancel a b zero swap = let d = a ∙ sym b in
      sym (cong₂ _∙_ recover recover) ∙ sym (assoc d b (d ∙ b))
      ∙ cong (d ∙_) (assoc b d b ∙ cong (_∙ b) swap ∙ sym (assoc d b b))
      ∙ assoc d d (b ∙ b) ∙ cong (_∙ (b ∙ b)) zero ∙ sym (lUnit (b ∙ b))
      where
      recover : (a ∙ sym b) ∙ b ≡ a
      recover = sym (assoc a (sym b) b) ∙ cong (a ∙_) (lCancel b) ∙ sym (rUnit a)

module On (k : ℕ) where
  private
    X = S₊ (suc k)
    i = ptSn (suc k)
    j = ptSn 11
    D = S₊∙ (suc k) ⋀∙ S₊∙ 11
    e : D ≃∙ S₊∙ (suc (k + 11))
    e = (⋀S (suc k) 11 , isEquiv-⋀S (suc k) 11) , refl

    module Based (f : X → W) (p : (x : X) → f x j ≡ refl) where
      centre : S₊∙ 11 →∙ Ω (S₊∙ 12)
      centre = f i , p i
      diff : X → S₊∙ 11 →∙ Ω (S₊∙ 12)
      fst (diff x) y = f x y ∙ sym (f i y)
      snd (diff x) = cong₂ _∙_ (p x) (cong sym (p i)) ∙ sym (rUnit refl)

      pointed : S₊∙ (suc k) →∙ (S₊∙ 11 →∙ Ω (S₊∙ 12) ∙)
      pointed = diff , →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ y → rCancel (f i y))

      smash : D →∙ Ω (S₊∙ 12)
      smash = Iso.inv SmashAdjIso pointed
      sphere-map = smash ∘∙ ≃∙map (invEquiv∙ e)

      abstract
        value : (x : X) (y : Y) → fst sphere-map (fst (fst e) (P.inr (x , y))) ≡ fst (diff x) y
        value x y = cong (fst smash) (retEq (fst e) (P.inr (x , y)))
          ∙ cong (λ g → fst (fst g x) y) (Iso.sec SmashAdjIso pointed)

        result : Power (k + 11) → Null (double ∘ f)
        result power = PT.map (λ h → double (f i) , λ x → funExt λ y →
          cancel (f x y) (f i y)
            (sym (cong (λ a → a ∙ a) (value x y)) ∙ h (fst (fst e) (P.inr (x , y))))
            (Adjoint.commute 10 centre (diff x) y)) (Adjoint.twice (k + 11) power sphere-map)

  abstract
    -- First trivialize only the evaluation axis. The other axis need
    -- not be null. Subtract it before passing to the smash quotient.
    constant : isConnected (3 + k) L → Power (k + 11) → (f : X → W) → Null (double ∘ f)
    constant con power f = PT.rec PT.squash₁ (λ p → Based.result f p power)
      (Dim.sphere (suc k) (λ x → f x j ≡ refl) (λ x → isConnectedPath (2 + k) con _ _))
