{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FreeKernel where

-- For a homomorphism to a group of exponent m with marked infinite
-- cyclic kernel, the equation mx = i·t gives an integral coordinate.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Int using (ℤ; pos; _·_; _+_; ·Comm; ·Assoc; isSetℤ)
open import Cubical.Data.Sigma using (Σ≡Prop)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; isInjective→isMono)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·≡·)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
import IntegralWindow
open IsGroupHom

module Along {H B : Group₀} (c : Comm H) (f : GroupHom H B)
  (axis : GroupHom ℤGroup H) (mono : isInjective axis)
  (killed : (i : ℤ) → isInKer f (fst axis i))
  (spans : (x : fst H) → isInKer f x → isInIm axis x)
  (m : ℕ) (bound : (x : fst B) → pos m ℤ[ B ]· x ≡ GroupStr.1g (snd B)) where
  private
    module X = GroupStr (snd H)
    scale = Torsion.scale H c m
    inj : isMono axis
    inj = isInjective→isMono axis mono

    opaque
      lift-multiple : (x : fst H) → Σ[ i ∈ ℤ ] fst axis i ≡ fst scale x
      lift-multiple x = T.rec (λ u v → Σ≡Prop (λ _ → X.is-set _ _)
        (inj {fst u} {fst v} (snd u ∙ sym (snd v)))) (λ w → w) (spans (fst scale x)
          (homPresℤ· f x (pos m) ∙ bound (fst f x)))

  rank : GroupHom H ℤGroup
  fst rank x = fst (lift-multiple x)
  snd rank = makeIsGroupHom λ x y → inj {fst (lift-multiple (x X.· y))}
    {fst (lift-multiple x) + fst (lift-multiple y)}
    (snd (lift-multiple _) ∙ pres· (snd scale) x y
      ∙ cong₂ X._·_ (sym (snd (lift-multiple x))) (sym (snd (lift-multiple y)))
      ∙ sym (pres· (snd axis) _ _))

  opaque
    on-axis : (i : ℤ) → fst rank (fst axis i) ≡ pos m · i
    on-axis i = inj {fst rank (fst axis i)} {pos m · i} (snd (lift-multiple (fst axis i))
      ∙ sym (homPresℤ· axis i (pos m)) ∙ cong (fst axis) (sym (ℤ·≡· (pos m) i)))

  module Normalize (k n : ℕ) (size : pos k · pos m ≡ pos (suc n)) where
    private module R = IntegralWindow.Mod n
    move : ℤ → fst H → fst H
    move i x = (pos k ℤ[ H ]· fst axis i) X.· x

    Normal : fst H → Type₀
    Normal x = R.Normal (fst rank x)

    opaque
      prop : (x : fst H) → isProp (Normal x)
      prop x = isSetℤ _ _

      change : (i : ℤ) (x : fst H) → fst rank (move i x) ≡ i · pos (suc n) + fst rank x
      change i x = pres· (snd rank) _ x ∙ cong (_+ fst rank x)
        (homPresℤ· rank (fst axis i) (pos k) ∙ sym (ℤ·≡· (pos k) _)
          ∙ cong (pos k ·_) (on-axis i) ∙ ·Assoc (pos k) (pos m) i
          ∙ cong (_· i) size ∙ ·Comm _ _)

      adjust : (x : fst H) → Σ[ i ∈ ℤ ] Normal (move i x)
      adjust x = fst a , subst R.Normal (sym (change (fst a) x)) (snd a)
        where
        a : Σ[ i ∈ ℤ ] R.Normal (i · pos (suc n) + fst rank x)
        a = R.adjust (fst rank x)

      unique : (i : ℤ) (x : fst H) → Normal x → Normal (move i x) → i ≡ pos 0
      unique i x p q = R.unique i (fst rank x) p (subst R.Normal (change i x) q)
