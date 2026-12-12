{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FreeScalar where

-- Powering a family of free maps by a pinch in the source.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Int using (ℤ; pos; negsuc; -_; ·IdR; -DistR·; -Involutive; abs; abs→⊎)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Data.Sigma.Base using (Σ-syntax)
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.HITs.Sn.Degree using (degree; degree∥₂Iso; degreeIdfun; degreeComp)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (homPresℤ·; ℤ·≡·)
open import BoundaryLift using (pinchMultiple; pinchMultiple-class)
import LineAdjunction as L
open import LineRead using (degree-coord)
open import CrossPower using (power)
open import FreeDesuspension using (D)

pinch : (n k : ℕ) → S₊ (suc n) → S₊ (suc n)
pinch n k = fst (pinchMultiple k (id∙ (S₊∙ (suc n))))

abstract
  value : (n k : ℕ) → degree (suc n) (pinch n k) ≡ pos k
  value n k = cong (fst (GroupEquiv→GroupHom (degree-coord n))) (sym (pinchMultiple-class n k e))
    ∙ homPresℤ· (GroupEquiv→GroupHom (degree-coord n)) ST.∣ e ∣₂ (pos k)
    ∙ sym (ℤ·≡· (pos k) (degree (suc n) (idfun _)))
    ∙ cong (λ z → Cubical.Data.Int._·_ (pos k) z) (degreeIdfun (suc n)) ∙ ·IdR _
    where
    e : S₊∙ (suc n) →∙ S₊∙ (suc n)
    e = id∙ (S₊∙ (suc n))

  equal : (n : ℕ) (f g : S₊ (suc n) → S₊ (suc n)) →
    degree (suc n) f ≡ degree (suc n) g → T.∥ f ≡ g ∥₁
  equal n f g h = Iso.fun (ST.PathIdTrunc₀Iso {a = f} {b = g})
    (isoFunInjective (degree∥₂Iso n) ST.∣ f ∣₂ ST.∣ g ∣₂ h)

  adjust : (n k : ℕ) (f g : S₊ (suc n) → S₊ (suc n)) →
    abs (degree (suc n) f) ≡ k → degree (suc n) g ≡ pos k →
    T.∥ Σ[ h ∈ (S₊ (suc n) → S₊ (suc n)) ] f ∘ h ≡ g ∥₁
  adjust n k f g a b with abs→⊎ (degree (suc n) f) k a
  ... | inl p = T.map (idfun _ ,_) (equal n f g (p ∙ sym b))
  ... | inr p = choose (Iso.inv d (negsuc 0)) (Iso.sec d (negsuc 0))
    where
    d : Iso ST.∥ (S₊ (suc n) → S₊ (suc n)) ∥₂ ℤ
    d = degree∥₂Iso n
    choose : (u : ST.∥ (S₊ (suc n) → S₊ (suc n)) ∥₂) → Iso.fun (degree∥₂Iso n) u ≡ negsuc 0 →
      T.∥ Σ[ h ∈ (S₊ (suc n) → S₊ (suc n)) ] f ∘ h ≡ g ∥₁
    choose = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → T.squash₁)) λ h r →
      T.map (h ,_) (equal n (f ∘ h) g (degreeComp (suc n) f h
        ∙ cong₂ Cubical.Data.Int._·_ p r ∙ sym (-DistR· (- pos k) (pos 1))
        ∙ cong (-_) (·IdR _) ∙ -Involutive _ ∙ sym b))

  compose : (n k : ℕ) (B : Pointed₀) (f : S₊∙ (suc n) →∙ Ω B)
    (x : S₊ (suc n)) → fst f (pinch n k x) ≡ power k (fst f x)
  compose n zero B f x = snd f
  compose n (suc k) B f x = cong (λ g → fst g x)
    (∙Π∘∙ n (id∙ _) (pinchMultiple k (id∙ _)) f
      ∙ sym (L.On.combine B n (f ∘∙ id∙ _) (f ∘∙ pinchMultiple k (id∙ _))))
    ∙ cong (fst f x ∙_) (compose n k B f x)

  scalar : {W : Type₀} (dim : D 7 W) (n k : ℕ) (B : Pointed₀) →
    isConnected 10 (typ B) → (f : W → S₊ (suc n) → typ (Ω B)) →
    T.∥ ((w : W) (x : S₊ (suc n)) → f w (pinch n k x) ≡ power k (f w x)) ∥₁
  scalar dim n k B c f = T.map (λ h w → compose n k B (f w , h w))
    (dim (λ w → f w (pt (S₊∙ (suc n))) ≡ refl)
      λ w → isConnectedPath 8 (isConnectedPath 9 c _ _) _ _)
