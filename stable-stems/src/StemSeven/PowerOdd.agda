{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.PowerOdd where

-- In the double-loop coefficient model both sides of the proposed
-- identity commute with negation. The operation on mod-three input
-- is additive by connectivity.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit; rCancel)
open import Cubical.Foundations.Path using (compPathr-cancel; compPathl-cancel)
open import Cubical.Foundations.HLevels using (isOfHLevel; isOfHLevelPath')
open import Cubical.Data.Sum.Base using (inl; inr)
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure using (0ₖ; _+ₖ_; -ₖ_; -ₖ^2; rCancelₖ)
open import Cubical.ZCohomology.Properties using (Kn→ΩKn+10ₖ)
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣ₖ_)
open import Cubical.ZCohomology.RingStructure.RingLaws using (-Distₗ; -Distᵣ)
open import HopfInvariantOne.SteenrodSource.Cubical.Homotopy.Connected using (isConnected→∙)
open import StemSeven.JamesAdemCube using (cube)
open import StemSeven.JamesModThree using (module Nine)
open import StemSeven.ReducedPower using (ThreeLaw; eight; module With)
open import StemSeven.CubeReduction using (Y)
open import StemSeven.PowerCoefficients using (module D₁₂; T₁₂; T₁₃; l₁₂)
open import StemSeven.TwelfthCoefficient using (comparison; agreement)
import StemSeven.PowerFibre as F
import StemSeven.HigherPower as H
import StemSeven.SecondPower as S

private
  module Auto (B T : Pointed₀) (c : isConnected 9 (typ (Ω B)))
    (level : isOfHLevel 14 (typ (Ω T))) (f : Ω B →∙ Ω T) where
    K = Ω B
    X = typ K
    b = pt K
    L = typ (Ω T)
    u = fst f
    F G : X → X → L
    F x y = u (x ∙ y)
    G x y = u x ∙ u y
    right : (x : X) → F x b ≡ G x b
    right x = cong u (sym (rUnit x)) ∙ rUnit (u x) ∙ cong (u x ∙_) (sym (snd f))
    left : (y : X) → F b y ≡ G b y
    left y = cong u (sym (lUnit y)) ∙ lUnit (u y) ∙ cong (_∙ u y) (sym (snd f))
    U V : X → K →∙ Ω T
    U x = (λ y → F x y ∙ sym (G x b)) ,
      cong (_∙ sym (G x b)) (right x) ∙ rCancel _
    V x = (λ y → G x y ∙ sym (G x b)) , rCancel _
    small : isOfHLevel 6 (K →∙ Ω T)
    small = isConnected→∙ {A = K} {B = Ω T} 9 5 c level

    abstract
      additive : (x y : X) → u (x ∙ y) ≡ u x ∙ u y
      additive x y = sym (compPathr-cancel (G x b) (F x y)) ∙
        cong (λ h → fst h y ∙ G x b) (eq x) ∙ compPathr-cancel (G x b) (G x y)
        where
        eq : (t : X) → U t ≡ V t
        eq t = Tr.rec (isOfHLevelPath' 5 small _ _)
          (λ p → cong U p ∙ →∙Homogeneous≡ (isHomogeneousPath _ _)
            (funExt (λ z → cong (_∙ sym (G b b)) (left z))) ∙ sym (cong V p))
          (fst (isConnectedSubtr 5 3 (isConnectedPath 8 c t b)))

  abstract
    invert : {A : Type₀} {a : A} (p q : a ≡ a) → p ∙ q ≡ refl → q ≡ sym p
    invert p q e = sym (compPathl-cancel (sym p) q) ∙ cong (sym p ∙_) e ∙ sym (rUnit _)

    cube-sign : (x : coHomK 4) → cube (-ₖ x) ≡ -ₖ cube x
    cube-sign x = cong ((-ₖ x) ⌣ₖ_) (sym (-Distₗ 4 4 x (-ₖ x))
      ∙ cong (-ₖ_ {n = 8}) (sym (-Distᵣ 4 4 x x)) ∙ -ₖ^2 (x ⌣ₖ x))
      ∙ sym (-Distₗ 4 8 x (x ⌣ₖ x))

left : coHomK 4 → typ T₁₂
left x = fst D₁₂.op (cube x)

abstract
  left-sign : (x : coHomK 4) → left (-ₖ x) ≡ sym (left x)
  left-sign x = cong (fst D₁₂.op) (cube-sign x)
    ∙ invert (left x) (fst D₁₂.op (-ₖ cube x))
      (sym (D₁₂.add (cube x) (-ₖ cube x)) ∙ cong (fst D₁₂.op) (rCancelₖ 12 (cube x))
        ∙ snd D₁₂.op)

module On (h : ThreeLaw) where
  open With h using (odd; additive)
  φ = fst odd
  ψ = F.On.ψ h
  right : coHomK 4 → typ T₁₂
  right x = ψ (φ x)

  abstract
    at-zero : ψ refl ≡ refl
    at-zero = cong ψ (sym (cong (cong Nine.ρ) (Kn→ΩKn+10ₖ 8)))
      ∙ F.On.on-integral h (0ₖ 8) ∙ snd (H.On.p₈ h)

    add : (x y : typ eight) → ψ (x ∙ y) ≡ ψ x ∙ ψ y
    add = Auto.additive Y T₁₃ (isConnectedPath 9 Nine.connected _ _) l₁₂ (ψ , at-zero)

    reverse : (x : typ eight) → ψ (sym x) ≡ sym (ψ x)
    reverse x = invert (ψ x) (ψ (sym x)) (sym (add x (sym x)) ∙ cong ψ (rCancel x) ∙ at-zero)

    right-sign : (x : coHomK 4) → right (-ₖ x) ≡ sym (right x)
    right-sign x = cong ψ (invert (φ x) (φ (-ₖ x))
      (sym (additive x (-ₖ x)) ∙ cong φ (rCancelₖ 4 x) ∙ snd odd)) ∙ reverse (φ x)

    positive : ((x : coHomK 4) → left x ≡ right x) → S.On.Identity h
    positive p = inl λ x → sym (agreement (cube x)) ∙ cong (invEq comparison) (p x)

    negative : ((x : coHomK 4) → left x ≡ sym (right x)) → S.On.Identity h
    negative p = inr λ x → sym (agreement (cube x))
      ∙ cong (invEq comparison) (p x ∙ sym (reverse (φ x)))
